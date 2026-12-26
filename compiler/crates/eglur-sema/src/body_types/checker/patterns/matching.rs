use super::bindings::alternatives::{Alternatives, Choice};
use super::*;

mod product;
use product::ProductRowCapture;
pub(in super::super) use product::{ProductPatterns, ProductRow};

#[derive(Default)]
struct CarrierBindings {
    enclosing: Option<OriginId>,
    overlap: Option<(OriginId, OriginId)>,
}

impl CarrierBindings {
    fn bind(&mut self, origin: OriginId) {
        if let Some(first) = self.enclosing {
            self.overlap.get_or_insert((first, origin));
        }
    }

    fn enter_alias(&mut self, origin: OriginId) -> Option<OriginId> {
        self.bind(origin);
        self.enclosing.replace(origin)
    }
}

#[derive(Clone, Copy)]
struct ValidatedLiteral<'hir> {
    value: ValidatedValue<'hir>,
    exact_domain: bool,
}

#[derive(Clone, Copy)]
enum ValidatedValue<'hir> {
    Known(PatternValue),
    String(&'hir Literal),
}

impl ValidatedLiteral<'_> {
    fn same_test(self, other: Self) -> bool {
        self.exact_domain == other.exact_domain
            && match (self.value, other.value) {
                (ValidatedValue::Known(a), ValidatedValue::Known(b)) => a == b,
                (ValidatedValue::String(a), ValidatedValue::String(b)) => a
                    .string_value()
                    .is_some_and(|text| Some(text) == b.string_value()),
                _ => false,
            }
    }
}

pub(in super::super) struct ValidatedMatchPattern<'hir> {
    head: PatternCheck<ValidatedLiteral<'hir>>,
    product: ProductRowCapture<'hir>,
    requirements: PatternRequirements,
    projection: TupleProjection<'hir>,
}

type FieldHead<L> = (Option<CanonicalTarget>, PatternExtent<L>);

#[derive(Default)]
struct TupleProjection<'hir> {
    fields: ProjectedFields<'hir>,
    proof: ProjectionProof,
}

#[derive(Default)]
enum ProjectedFields<'hir> {
    #[default]
    Unconstrained,
    One {
        slot: usize,
        ty: TypeId,
        first: FieldHead<ValidatedLiteral<'hir>>,
        rest: Vec<FieldHead<ValidatedLiteral<'hir>>>,
    },
    Multiple,
}

impl<'hir> TupleProjection<'hir> {
    fn record(
        &mut self,
        slot: usize,
        ty: TypeId,
        field: &PatternCheck<ValidatedLiteral<'hir>>,
        alternatives: Vec<PatternCheck<ValidatedLiteral<'hir>>>,
    ) {
        // A column proof also relies on the fields it projects away.
        self.proof = self.proof.max(field.projection);
        if field.field_totality().is_some() {
            return;
        }
        if !matches!(self.fields, ProjectedFields::Unconstrained) {
            self.fields = ProjectedFields::Multiple;
            return;
        }
        let mut tests = alternatives.into_iter().map(|test| {
            let extent = test.projected_extent();
            (test.constructor, extent)
        });
        self.fields = ProjectedFields::One {
            slot,
            ty,
            first: tests
                .next()
                .unwrap_or_else(|| (field.constructor.clone(), field.projected_extent())),
            rest: tests.collect(),
        };
    }
}

pub(in super::super) enum ProjectedRow {
    Complete {
        used_inhabitance: bool,
    },
    NeedsInhabitance,
    Column {
        slot: usize,
        ty: TypeId,
        used_inhabitance: bool,
        first: FieldHead<LiteralHead>,
        rest: Vec<FieldHead<LiteralHead>>,
    },
    Other,
}

struct PatternRequirements {
    tuple_types: Option<Vec<TypeId>>,
    selected_variants: Option<Vec<Requirement>>,
    include_intrinsic_variants: bool,
    choice_depth: usize,
}

enum Requirement {
    Variant(TypeId, CanonicalTarget),
    Begin,
    Next,
    End,
}

impl PatternRequirements {
    fn choice(&mut self, boundary: Requirement) {
        match boundary {
            Requirement::Begin => self.choice_depth += 1,
            Requirement::End => self.choice_depth -= 1,
            _ => {}
        }
        if let Some(requirements) = &mut self.selected_variants {
            requirements.push(boundary);
        }
    }
}

impl ValidatedMatchPattern<'_> {
    pub(in super::super) fn take_projection(
        &mut self,
        strings: &mut MatchStrings,
        file: FileId,
    ) -> Result<ProjectedRow, BodyTypingError> {
        if self.head.projection.proven() {
            return Ok(ProjectedRow::Complete {
                used_inhabitance: self.head.projection == ProjectionProof::Inhabitance,
            });
        }
        let proof = self.projection.proof;
        if proof == ProjectionProof::MissingInhabitance {
            return Ok(ProjectedRow::NeedsInhabitance);
        }
        let ProjectedFields::One {
            slot,
            ty,
            first,
            rest,
        } = std::mem::take(&mut self.projection.fields)
        else {
            return Ok(ProjectedRow::Other);
        };
        let mut lower = |(head, extent): FieldHead<ValidatedLiteral<'_>>| {
            Ok::<_, BodyTypingError>((head, extent.for_search(strings, file)?))
        };
        Ok(ProjectedRow::Column {
            slot,
            ty,
            used_inhabitance: proof == ProjectionProof::Inhabitance,
            first: lower(first)?,
            rest: rest.into_iter().map(lower).collect::<Result<_, _>>()?,
        })
    }

    pub(in super::super) fn for_search(
        self,
        strings: &mut MatchStrings,
        file: FileId,
        use_nested: bool,
    ) -> Result<(PatternCheck, Option<ProductRow>, Vec<TypeId>), BodyTypingError> {
        let row = self.product.finish(&self.head, strings, file)?;
        let head = PatternCheck {
            constructor: self.head.constructor,
            extent: self.head.extent.for_search(strings, file)?,
            requires_never: self.head.requires_never,
            projection: self.head.projection,
            nested: match self.head.nested {
                Some(pattern) if use_nested => Some(NestedConstructor {
                    head: pattern.head,
                    extent: pattern.extent.for_search(strings, file)?,
                    child: pattern.child,
                }),
                _ => None,
            },
            binding: self.head.binding,
            witness: self.head.witness,
        };
        Ok((head, row, self.requirements.tuple_types.unwrap_or_default()))
    }
}

impl PatternExtent<ValidatedLiteral<'_>> {
    fn for_search(
        self,
        strings: &mut MatchStrings,
        file: FileId,
    ) -> Result<PatternExtent<LiteralHead>, BodyTypingError> {
        Ok(match self {
            PatternExtent::All => PatternExtent::All,
            PatternExtent::Partial => PatternExtent::Partial,
            PatternExtent::WithKnownMiss => PatternExtent::WithKnownMiss,
            PatternExtent::Literal(head) => PatternExtent::Literal(LiteralHead {
                value: head.value.for_search(strings, file)?,
                exact_domain: head.exact_domain,
            }),
        })
    }
}

impl ValidatedValue<'_> {
    fn for_search(
        self,
        strings: &mut MatchStrings,
        file: FileId,
    ) -> Result<PatternValue, BodyTypingError> {
        match self {
            Self::Known(value) => Ok(value),
            Self::String(literal) => {
                let decoded =
                    literal
                        .string_value()
                        .ok_or(BodyTypingError::InvalidSourceLiteral {
                            file,
                            origin: literal.origin(),
                        })?;
                Ok(PatternValue::Open(OpenLiteral::String(
                    strings.intern(decoded),
                )))
            }
        }
    }
}

enum PatternPlan<'hir> {
    Complete(Outcome<PatternCheck<ValidatedLiteral<'hir>>>),
    Child {
        pattern: PatternId,
        expected: TypeId,
        field: Option<usize>,
        continuation: PatternContinuation<'hir>,
    },
}

enum PatternContinuation<'hir> {
    Choice(Box<ChoiceFrame<'hir>>),
    Alias {
        binding: LocalBindingId,
        expected: TypeId,
        enclosing: Option<OriginId>,
    },
    Group,
    UnaryVariant(CanonicalTarget),
    Tuple {
        cursor: PatternElementCursor<'hir>,
        types: Vec<TypeId>,
        check: PatternCheck<ValidatedLiteral<'hir>>,
    },
    Variant {
        cursor: PatternElementCursor<'hir>,
        templates: Vec<TypeId>,
        replacements: BTreeMap<GenericParameterId, TypeId>,
        declaration: CanonicalTarget,
        check: PatternCheck<ValidatedLiteral<'hir>>,
    },
}

struct ChoiceFrame<'hir> {
    patterns: &'hir [PatternId],
    index: usize,
    bindings: Choice<'hir>,
    row_start: Option<usize>,
}

// Binding validation visits every written choice. Coverage and structural
// equality see a single ordered choice until another field is entered.
struct FieldChoice<'hir> {
    depth: usize,
    tests: Vec<PatternCheck<ValidatedLiteral<'hir>>>,
    alias: Option<LocalBindingId>,
}

impl<'hir> FieldChoice<'hir> {
    fn push(&mut self, mut check: PatternCheck<ValidatedLiteral<'hir>>) {
        // An alias around a group also binds branches emitted before the
        // walk returns to the alias itself.
        if let Some(binding) = self.alias {
            check = check.bind_whole(binding);
        }
        self.tests.push(check);
    }
}

struct PatternElementCursor<'hir> {
    elements: &'hir [PatternElement],
    next_element: usize,
    next_type: usize,
}

impl<'hir> PatternElementCursor<'hir> {
    fn new(elements: &'hir [PatternElement]) -> Self {
        Self {
            elements,
            next_element: 0,
            next_type: 0,
        }
    }

    fn next(&mut self, type_count: usize) -> Option<(PatternId, usize)> {
        while let Some(element) = self.elements.get(self.next_element) {
            self.next_element += 1;
            match element {
                PatternElement::Pattern(pattern) => {
                    let type_index = self.next_type;
                    self.next_type += 1;
                    return Some((*pattern, type_index));
                }
                PatternElement::Rest(_) => self.next_type = type_count,
            }
        }
        None
    }
}

impl<'input, 'hir, 'support> BodyChecker<'input, 'hir, 'support> {
    pub(in super::super) fn type_match_pattern<'body>(
        &mut self,
        context: BodyContext<'_, 'body>,
        pattern_id: PatternId,
        expected: TypeId,
        search: Option<&branching::ArmSearch>,
    ) -> Result<Outcome<Vec<ValidatedMatchPattern<'body>>>, BodyFlow> {
        context
            .body
            .pattern(pattern_id)
            .ok_or(BodyTypingError::WrongBodyPattern(pattern_id))?;
        self.pattern_bindings.begin(context.module, pattern_id);
        let mut alternatives = Alternatives::default();
        let mut leaves: Vec<ValidatedMatchPattern<'body>> = Vec::new();
        let mut owners = matches!(
            self.signatures.types().ownership_root(expected)?,
            Some(crate::OwnershipRoot::Optional { .. } | crate::OwnershipRoot::Result { .. })
        )
        .then(CarrierBindings::default);
        let mut pending = (pattern_id, expected);
        let mut continuations = Vec::new();
        let mut field_depth = 0usize;
        let mut field_choices = Vec::<FieldChoice>::new();
        let mut projection = TupleProjection::default();
        let mut field_alternatives = Vec::new();
        let tuple_scrutinee = matches!(self.signatures.types().kind(expected)?, TypeKind::Tuple(_));
        let capture_witness = search.is_some_and(branching::ArmSearch::checks_nested);
        let new_requirements = || PatternRequirements {
            choice_depth: 0,
            tuple_types: capture_witness.then(Vec::new),
            selected_variants: search.map(|_| Vec::new()),
            include_intrinsic_variants: search.is_some_and(branching::ArmSearch::has_open_domain),
        };
        let never = self.signatures.types().never();
        let mut requirements = new_requirements();
        let capture_row = matches!(
            self.signatures.types().kind(expected)?,
            TypeKind::Nominal { .. } | TypeKind::Tuple(_)
        );
        let mut row = ProductRowCapture::new(capture_row);
        loop {
            let mut expected_type = pending.1;
            let mut plan = self.prepare_match_pattern(
                context,
                pending.0,
                pending.1,
                owners.as_mut(),
                &mut requirements,
                &mut alternatives,
            )?;
            row.visit(&plan);
            if pending.1 == never
                && let PatternPlan::Complete(Outcome::Known(part)) = &mut plan
            {
                part.requires_never = true;
            }
            loop {
                match plan {
                    PatternPlan::Child {
                        pattern,
                        expected,
                        field,
                        mut continuation,
                    } => {
                        if let Some(slot) = field {
                            row.enter_field(slot);
                            field_depth += 1;
                        }
                        let active = field_choices.last_mut().filter(|f| f.depth == field_depth);
                        match (&mut continuation, active) {
                            (PatternContinuation::Choice(choice), None) if field_depth != 0 => {
                                field_choices.push(FieldChoice {
                                    depth: field_depth,
                                    tests: Vec::new(),
                                    alias: None,
                                });
                                choice.row_start = Some(row.begin_choice());
                                requirements.choice(Requirement::Begin);
                            }
                            (PatternContinuation::Alias { binding, .. }, Some(field)) => {
                                field.alias.get_or_insert(*binding);
                            }
                            _ => {}
                        }
                        continuations.push((continuation, field, expected_type, leaves.len()));
                        pending = (pattern, expected);
                        break;
                    }
                    PatternPlan::Complete(mut outcome) => {
                        if capture_witness
                            && let Outcome::Known(check) = &mut outcome
                            && check.witness.is_none()
                            && matches!(
                                check.extent,
                                PatternExtent::All | PatternExtent::Literal(_)
                            )
                        {
                            check.witness = Some(match &check.constructor {
                                Some(head) => PatternWitness::Variant(expected_type, head.clone()),
                                None => PatternWitness::Value(expected_type),
                            });
                        }
                        let Some((continuation, field, parent_type, start)) = continuations.pop()
                        else {
                            if matches!(outcome, Outcome::Known(_))
                                && let Some(poison) = self.match_binding_error(
                                    context,
                                    pattern_id,
                                    owners.and_then(|b| b.overlap),
                                    alternatives,
                                )?
                            {
                                return Ok(Outcome::Poisoned(poison));
                            }
                            return Ok(outcome.map(|head| {
                                if leaves.is_empty() {
                                    leaves.push(ValidatedMatchPattern {
                                        head,
                                        product: row,
                                        requirements,
                                        projection,
                                    });
                                }
                                leaves
                            }));
                        };
                        if let PatternContinuation::Choice(mut choice) = continuation {
                            let Outcome::Known(child) = outcome else {
                                return Ok(outcome.map(|_| unreachable!()));
                            };
                            let id = choice.patterns[choice.index];
                            let origin = context
                                .body
                                .pattern(id)
                                .ok_or(BodyTypingError::WrongBodyPattern(id))?
                                .origin();
                            choice.index += 1;
                            let next = choice.patterns.get(choice.index).copied();
                            alternatives.finish_branch(
                                &mut choice.bindings,
                                origin,
                                next.is_some(),
                            );

                            if field_depth == 0 {
                                // Top-level alternatives feed ordered search one at a time.
                                if leaves.len() == start {
                                    leaves.push(ValidatedMatchPattern {
                                        head: child,
                                        product: std::mem::replace(
                                            &mut row,
                                            ProductRowCapture::new(capture_row),
                                        ),
                                        requirements: std::mem::replace(
                                            &mut requirements,
                                            new_requirements(),
                                        ),
                                        projection: std::mem::take(&mut projection),
                                    });
                                }
                            } else if next.is_some() {
                                field_choices
                                    .last_mut()
                                    .expect("open field choice")
                                    .push(child);
                                row.next_alternative();
                                requirements.choice(Requirement::Next);
                            } else {
                                // The last branch of a nested choice also ends the
                                // enclosing alternative. Only the outer choice reduces it.
                                let check = if let Some(start) = choice.row_start {
                                    let mut field = field_choices.pop().expect("open field choice");
                                    field.push(child);
                                    let check = self.field_choice(
                                        parent_type,
                                        &mut field.tests,
                                        tuple_scrutinee,
                                    )?;
                                    if tuple_scrutinee
                                        && field_depth == 1
                                        && matches!(
                                            check.projected_extent(),
                                            PatternExtent::Partial
                                        )
                                    {
                                        field_alternatives = field.tests;
                                    }
                                    row.end_choice(start, &check);
                                    requirements.choice(Requirement::End);
                                    check
                                } else {
                                    child
                                };
                                expected_type = parent_type;
                                plan = PatternPlan::Complete(Outcome::Known(check));
                                continue;
                            }
                            if let Some(next) = next {
                                continuations.push((
                                    PatternContinuation::Choice(choice),
                                    None,
                                    parent_type,
                                    leaves.len(),
                                ));
                                pending = (next, parent_type);
                                break;
                            }
                            expected_type = parent_type;
                            plan =
                                PatternPlan::Complete(Outcome::Known(PatternCheck::irrefutable()));
                            continue;
                        }
                        if let PatternContinuation::Alias { binding, .. } = &continuation {
                            if field_depth == 0 {
                                for leaf in &mut leaves[start..] {
                                    leaf.head.binding = Some(RootPatternBinding::Whole(*binding));
                                }
                            } else if let Some(field) = field_choices.last_mut()
                                && field.depth == field_depth
                                && field.alias == Some(*binding)
                            {
                                field.alias = None;
                            }
                        }
                        if let Some(slot) = field {
                            row.leave_field();
                            field_depth -= 1;
                            if field_depth == 0
                                && tuple_scrutinee
                                && matches!(continuation, PatternContinuation::Tuple { .. })
                                && let Outcome::Known(child) = &outcome
                            {
                                projection.record(
                                    slot,
                                    expected_type,
                                    child,
                                    std::mem::take(&mut field_alternatives),
                                );
                            }
                        }
                        expected_type = parent_type;
                        plan = self.resume_match_pattern(continuation, outcome, owners.as_mut())?;
                    }
                }
            }
        }
    }

    fn field_choice<'body>(
        &mut self,
        ty: TypeId,
        fields: &mut Vec<PatternCheck<ValidatedLiteral<'body>>>,
        tuple_scrutinee: bool,
    ) -> Result<PatternCheck<ValidatedLiteral<'body>>, BodyFlow> {
        // One complete alternative suffices. Prefer the least demanding proof;
        // binding and guard evaluation still follow the written order.
        if let Some((index, _)) = fields
            .iter()
            .enumerate()
            .filter_map(|(i, field)| field.field_totality().map(|proof| (i, proof)))
            .filter(|(_, proof)| *proof != ProjectionProof::MissingInhabitance)
            .min_by_key(|(_, proof)| *proof)
        {
            return Ok(fields.swap_remove(index));
        }
        if let Some(first) = fields.first()
            && first.constructor.is_none()
            && let PatternExtent::Literal(literal) = first.extent
            && fields.iter().skip(1).all(|field| field.constructor.is_none()
                && matches!(field.extent, PatternExtent::Literal(other) if literal.same_test(other)))
        {
            return Ok(fields.swap_remove(0));
        }
        let mut field = PatternCheck::partial();
        field.requires_never = fields.iter().all(|f| f.requires_never);
        let Some(domain) = self.tuple_field_domain(ty)? else {
            if tuple_scrutinee {
                field.projection = ProjectionProof::MissingInhabitance;
            }
            return Ok(field);
        };
        // Try the union without dependent payload proofs first. A redundant
        // alternative must not increase the requirements of the whole choice.
        let covers = |limit| {
            domain.covers_choices(fields.iter().map(|field| {
                let extent = if field.projection <= limit {
                    field.projected_extent()
                } else {
                    field.extent
                };
                let extent = match extent {
                    PatternExtent::All => PatternExtent::All,
                    PatternExtent::Literal(ValidatedLiteral {
                        value: ValidatedValue::Known(value),
                        exact_domain,
                    }) => PatternExtent::Literal(LiteralHead {
                        value,
                        exact_domain,
                    }),
                    _ => PatternExtent::Partial,
                };
                (field.constructor.as_ref(), extent)
            }))
        };
        let has = |proof| fields.iter().any(|f| f.projection == proof);
        if !tuple_scrutinee {
            if covers(ProjectionProof::Structural) {
                field.extent = PatternExtent::All;
            }
        } else if !domain.uses_inhabitance() && covers(ProjectionProof::Complete) {
            field.projection = ProjectionProof::Complete;
        } else if (domain.uses_inhabitance() || has(ProjectionProof::Inhabitance))
            && covers(ProjectionProof::Inhabitance)
        {
            field.projection = ProjectionProof::Inhabitance;
        } else if has(ProjectionProof::MissingInhabitance) {
            field.projection = ProjectionProof::MissingInhabitance;
        }
        Ok(field)
    }

    fn prepare_match_pattern<'body>(
        &mut self,
        context: BodyContext<'_, 'body>,
        pattern_id: PatternId,
        expected: TypeId,
        owners: Option<&mut CarrierBindings>,
        requirements: &mut PatternRequirements,
        alternatives: &mut Alternatives<'body>,
    ) -> Result<PatternPlan<'body>, BodyFlow> {
        let BodyContext {
            module,
            source,
            body,
            ..
        } = context;
        let pattern = body
            .pattern(pattern_id)
            .ok_or(BodyTypingError::WrongBodyPattern(pattern_id))?;
        match pattern.kind() {
            PatternKind::Binding(name) => {
                if let TypeKind::Nominal {
                    head: NominalHead::Declaration(owner),
                    ..
                } = self.signatures.types().kind(expected)?
                {
                    match self.signatures.enum_variant_names(owner) {
                        FactState::Known(names)
                            if names.contains(
                                &NameKey::from_hir(name).expect("valid binding name"),
                            ) =>
                        {
                            let spelling = name.text().expect("valid binding name");
                            let variant = format!("{}::{spelling}", self.format_type(expected)?);
                            let span = source.origin_span(name.origin()).cloned().ok_or(
                                BodyTypingError::MissingOriginSpan {
                                    file: source.file(),
                                    origin: name.origin(),
                                },
                            )?;
                            let poison = crate::diagnostic::record_name_ambiguous(
                                self.diagnostics,
                                span,
                                spelling,
                                [format!("binding `{spelling}`"), variant],
                            )?;
                            return Ok(PatternPlan::Complete(Outcome::Poisoned(poison)));
                        }
                        FactState::Poisoned(poison) => {
                            return Ok(PatternPlan::Complete(Outcome::Poisoned(poison.clone())));
                        }
                        FactState::Unperformed => {
                            return Ok(PatternPlan::Complete(Outcome::Unperformed));
                        }
                        FactState::Known(_) | FactState::NotApplicable => {}
                    }
                }
                let binding = self.pattern_binding(
                    module,
                    body.id(),
                    crate::resolve::PatternBindingSite::Name(pattern_id),
                    name.origin(),
                )?;
                self.pattern_bindings
                    .observe(binding, pattern_id, name.origin())?;
                alternatives.bind(binding, name, expected);
                self.pattern_bindings.type_binding(binding, expected)?;
                if let Some(owners) = owners
                    && self.signatures.types().ownership_root(expected)?.is_some()
                {
                    owners.bind(name.origin());
                }
                Ok(PatternPlan::Complete(Outcome::Known(
                    PatternCheck::irrefutable().bind_whole(binding),
                )))
            }
            PatternKind::Wildcard => Ok(PatternPlan::Complete(Outcome::Known(
                PatternCheck::irrefutable(),
            ))),
            PatternKind::Alias { name, pattern } => {
                let binding = self.pattern_binding(
                    module,
                    body.id(),
                    crate::resolve::PatternBindingSite::Name(pattern_id),
                    name.origin(),
                )?;
                self.pattern_bindings
                    .observe(binding, pattern_id, name.origin())?;
                alternatives.bind(binding, name, expected);
                let enclosing = match owners {
                    Some(owners) if self.signatures.types().ownership_root(expected)?.is_some() => {
                        owners.enter_alias(name.origin())
                    }
                    Some(owners) => owners.enclosing,
                    None => None,
                };
                Ok(PatternPlan::Child {
                    pattern: *pattern,
                    expected,
                    field: None,
                    continuation: PatternContinuation::Alias {
                        binding,
                        expected,
                        enclosing,
                    },
                })
            }
            PatternKind::Group(pattern) => Ok(PatternPlan::Child {
                pattern: *pattern,
                expected,
                field: None,
                continuation: PatternContinuation::Group,
            }),
            PatternKind::Literal(literal) => {
                let actual =
                    self.type_literal(source, literal, TypeRequest::local(Some(expected)))?;
                match actual {
                    Outcome::Known(actual)
                        if self.signatures.types().is_assignable(actual.ty, expected)? =>
                    {
                        let value = match literal.kind() {
                            LiteralKind::Bool => Some(ValidatedValue::Known(PatternValue::Bool(
                                literal.bool_value().ok_or(
                                    BodyTypingError::InvalidSourceLiteral {
                                        file: source.file(),
                                        origin: literal.origin(),
                                    },
                                )?,
                            ))),
                            LiteralKind::String => Some(ValidatedValue::String(literal)),
                            _ => actual.numeric_constant.map(|value| {
                                ValidatedValue::Known(match value {
                                    NumericConstant::Integer(n) => PatternValue::Integer(n),
                                    NumericConstant::Float(f) => {
                                        PatternValue::Open(OpenLiteral::Float(f))
                                    }
                                })
                            }),
                        };
                        let extent = value.map_or(PatternExtent::Partial, |value| {
                            PatternExtent::Literal(ValidatedLiteral {
                                value,
                                exact_domain: actual.ty == expected,
                            })
                        });
                        Ok(PatternPlan::Complete(Outcome::Known(PatternCheck::leaf(
                            extent,
                        ))))
                    }
                    Outcome::Known(actual) => self
                        .pattern_type_mismatch(
                            source,
                            pattern.origin(),
                            "literal",
                            expected,
                            Some(actual.ty),
                        )
                        .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison))),
                    other => Ok(PatternPlan::Complete(
                        other.map(|_| PatternCheck::partial()),
                    )),
                }
            }
            PatternKind::Unit => {
                let unit = self.primitive(PrimitiveType::Unit)?;
                if expected == unit {
                    Ok(PatternPlan::Complete(Outcome::Known(
                        PatternCheck::irrefutable(),
                    )))
                } else {
                    self.pattern_type_mismatch(source, pattern.origin(), "unit", expected, None)
                        .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)))
                }
            }
            PatternKind::Tuple(elements) => {
                if requirements.choice_depth == 0
                    && let Some(tuples) = &mut requirements.tuple_types
                {
                    tuples.push(expected);
                }
                self.prepare_tuple_pattern(context, pattern_id, elements, expected)
            }
            PatternKind::Variant { payload, .. } => {
                self.prepare_variant_pattern(context, pattern_id, payload, expected, requirements)
            }
            PatternKind::Or(patterns) => Ok(PatternPlan::Child {
                pattern: *patterns
                    .first()
                    .ok_or(BodyTypingError::WrongBodyPattern(pattern_id))?,
                expected,
                field: None,
                continuation: PatternContinuation::Choice(Box::new(ChoiceFrame {
                    patterns,
                    index: 0,
                    bindings: alternatives.begin(),
                    row_start: None,
                })),
            }),
            PatternKind::Struct { .. } => Ok(PatternPlan::Complete(self.unsupported(
                TypecheckCapability::CheckAdvancedPatterns,
                source,
                pattern.origin(),
            ))),
            PatternKind::Invalid => Ok(PatternPlan::Complete(Outcome::Poisoned(
                source.invalid_poison(pattern.origin()).cloned().ok_or(
                    BodyTypingError::MissingOriginSpan {
                        file: source.file(),
                        origin: pattern.origin(),
                    },
                )?,
            ))),
        }
    }

    fn prepare_tuple_pattern<'body>(
        &mut self,
        context: BodyContext<'_, 'body>,
        pattern_id: PatternId,
        elements: &'body [PatternElement],
        expected: TypeId,
    ) -> Result<PatternPlan<'body>, BodyFlow> {
        let source = context.source;
        let origin = context
            .body
            .pattern(pattern_id)
            .ok_or(BodyTypingError::WrongBodyPattern(pattern_id))?
            .origin();
        let TypeKind::Tuple(types) = self.signatures.types().kind(expected)? else {
            return self
                .pattern_type_mismatch(source, origin, "tuple", expected, None)
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        };
        let explicit = elements
            .iter()
            .filter(|element| matches!(element, PatternElement::Pattern(_)))
            .count();
        let has_rest = elements
            .iter()
            .any(|element| matches!(element, PatternElement::Rest(_)));
        if (!has_rest && explicit != types.len()) || (has_rest && explicit > types.len()) {
            return self
                .type_error(
                    source,
                    origin,
                    "PATTERN_ARITY_MISMATCH",
                    "tuple pattern arity mismatch",
                    BTreeMap::from([
                        (
                            Box::<str>::from("expected_count"),
                            self.diagnostic_count(types.len())?,
                        ),
                        (
                            Box::<str>::from("actual_count"),
                            self.diagnostic_count(explicit)?,
                        ),
                    ]),
                )
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        }
        let mut cursor = PatternElementCursor::new(elements);
        let Some((pattern, type_index)) = cursor.next(types.len()) else {
            return Ok(PatternPlan::Complete(Outcome::Known(
                PatternCheck::irrefutable(),
            )));
        };
        let types = types[..explicit].to_vec();

        #[cfg(test)]
        super::tuple_tests::observe_copy(types.len());

        Ok(PatternPlan::Child {
            pattern,
            expected: types[type_index],
            field: Some(type_index),
            continuation: PatternContinuation::Tuple {
                cursor,
                types,
                check: PatternCheck {
                    witness: Some(PatternWitness::Value(expected)),
                    ..PatternCheck::irrefutable()
                },
            },
        })
    }

    fn prepare_variant_pattern<'body>(
        &mut self,
        context: BodyContext<'_, 'body>,
        pattern_id: PatternId,
        payload: &'body eglur_hir::PatternPayload,
        expected: TypeId,
        requirements: &mut PatternRequirements,
    ) -> Result<PatternPlan<'body>, BodyFlow> {
        let source = context.source;
        let pattern = context
            .body
            .pattern(pattern_id)
            .ok_or(BodyTypingError::WrongBodyPattern(pattern_id))?;
        let (target, kind) = match self.pattern_constructor_target(
            context.module,
            source,
            pattern_id,
            pattern.origin(),
        )? {
            Outcome::Known(target) => target,
            Outcome::Poisoned(poison) => {
                return Ok(PatternPlan::Complete(Outcome::Poisoned(poison)));
            }
            Outcome::Deferred => return Ok(PatternPlan::Complete(Outcome::Deferred)),
            Outcome::Unperformed | Outcome::NotApplicable => {
                return Ok(PatternPlan::Complete(Outcome::Unperformed));
            }
        };
        if matches!(payload, eglur_hir::PatternPayload::Named(_)) && kind.is_type_namespace_target()
        {
            return Ok(PatternPlan::Complete(self.unsupported(
                TypecheckCapability::CheckAdvancedPatterns,
                source,
                pattern.origin(),
            )));
        }
        if kind != ResolvedTargetKind::VariantConstructor {
            return self
                .pattern_type_mismatch(source, pattern.origin(), "variant", expected, None)
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        }
        let contract = self.pattern_constructor_contract(&target)?;
        let parameter_set = contract
            .generic_parameters
            .iter()
            .cloned()
            .collect::<BTreeSet<_>>();
        let mut replacements = BTreeMap::new();
        let inferred =
            self.infer_constraints(contract.result, expected, &parameter_set, &mut replacements)?;
        if inferred == ConstraintOutcome::Conflict
            || !contract
                .generic_parameters
                .iter()
                .all(|parameter| replacements.contains_key(parameter))
        {
            return self
                .pattern_type_mismatch(
                    source,
                    pattern.origin(),
                    "variant",
                    expected,
                    Some(contract.result),
                )
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        }
        let result = self
            .signatures
            .types_mut()
            .substitute(contract.result, &replacements)?;
        if result != expected {
            return self
                .pattern_type_mismatch(source, pattern.origin(), "variant", expected, Some(result))
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        }
        let actual_form = ConstructorPayloadForm::from_pattern(payload);
        let expected_form = contract.shape.form();
        if expected_form != actual_form {
            let TypeKind::Nominal { head, .. } = self.signatures.types().kind(result)? else {
                return Err(BodyTypingError::UnexpectedSignatureKind {
                    target: contract.declaration,
                    expected: "variant with a nominal result",
                }
                .into());
            };
            let owner = match head {
                NominalHead::Declaration(target) => self.target_label(target),
                NominalHead::Intrinsic(intrinsic) => intrinsic.spelling().to_owned(),
            };
            let variant = self
                .target_name(&contract.declaration)
                .map_or_else(|| self.target_label(&contract.declaration), str::to_owned);
            return self
                .type_error(
                    source,
                    pattern.origin(),
                    "PATTERN_PAYLOAD_FORM_MISMATCH",
                    "pattern payload form mismatch",
                    BTreeMap::from([
                        (Box::<str>::from("owner"), DiagnosticDataValue::from(owner)),
                        (
                            Box::<str>::from("variant"),
                            DiagnosticDataValue::from(variant),
                        ),
                        (
                            Box::<str>::from("expected_form"),
                            DiagnosticDataValue::from(expected_form.spelling()),
                        ),
                        (
                            Box::<str>::from("actual_form"),
                            DiagnosticDataValue::from(actual_form.spelling()),
                        ),
                    ]),
                )
                .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
        }
        match (contract.shape, payload) {
            (PatternConstructorShape::Absent, eglur_hir::PatternPayload::Absent) => {
                Ok(PatternPlan::Complete(Outcome::Known(
                    PatternCheck::variant(contract.declaration, PatternCheck::irrefutable()),
                )))
            }
            (
                PatternConstructorShape::Tuple(arity),
                eglur_hir::PatternPayload::Positional(elements),
            ) => {
                let explicit = elements
                    .iter()
                    .filter(|element| matches!(element, PatternElement::Pattern(_)))
                    .count();
                let has_rest = elements
                    .iter()
                    .any(|element| matches!(element, PatternElement::Rest(_)));
                if (!has_rest && explicit != arity) || (has_rest && explicit > arity) {
                    return self
                        .type_error(
                            source,
                            pattern.origin(),
                            "PATTERN_ARITY_MISMATCH",
                            "variant pattern arity mismatch",
                            BTreeMap::from([
                                (
                                    Box::<str>::from("expected_count"),
                                    self.diagnostic_count(arity)?,
                                ),
                                (
                                    Box::<str>::from("actual_count"),
                                    self.diagnostic_count(explicit)?,
                                ),
                            ]),
                        )
                        .map(|poison| PatternPlan::Complete(Outcome::Poisoned(poison)));
                }
                if let Some(variants) = &mut requirements.selected_variants
                    && (requirements.include_intrinsic_variants
                        || matches!(contract.declaration, CanonicalTarget::Source(_)))
                {
                    variants.push(Requirement::Variant(expected, contract.declaration.clone()));
                }
                let mut cursor = PatternElementCursor::new(elements);
                let Some((pattern, type_index)) = cursor.next(arity) else {
                    let mut pattern =
                        PatternCheck::variant(contract.declaration, PatternCheck::irrefutable());
                    if let Some(carrier) = self.failure_carrier(expected)?
                        && let Some([present, absent]) = self.match_variant_universe(expected)?
                    {
                        let never = self.signatures.types().never();
                        pattern.requires_never = match pattern.constructor.as_ref() {
                            Some(v) if v == present => carrier.payload == never,
                            Some(v) if v == absent => carrier.error == Some(never),
                            _ => false,
                        };
                    }
                    return Ok(PatternPlan::Complete(Outcome::Known(pattern)));
                };
                let types = self.pattern_constructor_prefix(&contract.declaration, explicit)?;
                let child_type = self
                    .signatures
                    .types_mut()
                    .substitute(types[type_index], &replacements)?;
                Ok(PatternPlan::Child {
                    pattern,
                    expected: child_type,
                    field: Some(type_index),
                    continuation: if arity == 1 {
                        PatternContinuation::UnaryVariant(contract.declaration)
                    } else {
                        PatternContinuation::Variant {
                            cursor,
                            templates: types,
                            replacements,
                            declaration: contract.declaration,
                            check: PatternCheck::irrefutable(),
                        }
                    },
                })
            }
            (PatternConstructorShape::Named, eglur_hir::PatternPayload::Named(_)) => {
                Ok(PatternPlan::Complete(self.unsupported(
                    TypecheckCapability::CheckAdvancedPatterns,
                    source,
                    pattern.origin(),
                )))
            }
            _ => Err(BodyFlow::Internal(
                BodyTypingError::InconsistentConstructorPayloadForm {
                    expected: expected_form.spelling(),
                    actual: actual_form.spelling(),
                },
            )),
        }
    }

    fn resume_match_pattern<'body>(
        &mut self,
        continuation: PatternContinuation<'body>,
        outcome: Outcome<PatternCheck<ValidatedLiteral<'body>>>,
        owners: Option<&mut CarrierBindings>,
    ) -> Result<PatternPlan<'body>, BodyFlow> {
        match continuation {
            PatternContinuation::Choice(_) => unreachable!("choices resume in the pattern walk"),
            PatternContinuation::Alias {
                binding,
                expected,
                enclosing,
            } => {
                if let Some(owners) = owners {
                    owners.enclosing = enclosing;
                }
                if let Outcome::Known(_) = &outcome {
                    self.pattern_bindings.type_binding(binding, expected)?;
                }
                Ok(PatternPlan::Complete(
                    outcome.map(|check| check.bind_whole(binding)),
                ))
            }
            PatternContinuation::Group => Ok(PatternPlan::Complete(outcome)),
            PatternContinuation::UnaryVariant(declaration) => {
                Ok(PatternPlan::Complete(outcome.map(|payload| {
                    PatternCheck::variant(declaration, payload)
                })))
            }
            PatternContinuation::Tuple {
                mut cursor,
                types,
                mut check,
            } => {
                let Outcome::Known(child) = outcome else {
                    return Ok(PatternPlan::Complete(outcome));
                };
                check.merge_tuple_field(child);

                let Some((pattern, type_index)) = cursor.next(types.len()) else {
                    return Ok(PatternPlan::Complete(Outcome::Known(check)));
                };
                Ok(PatternPlan::Child {
                    pattern,
                    expected: types[type_index],
                    field: Some(type_index),
                    continuation: PatternContinuation::Tuple {
                        cursor,
                        types,
                        check,
                    },
                })
            }
            PatternContinuation::Variant {
                mut cursor,
                templates,
                replacements,
                declaration,
                mut check,
            } => {
                let Outcome::Known(child) = outcome else {
                    return Ok(PatternPlan::Complete(outcome));
                };
                check.merge(child);

                let Some((pattern, type_index)) = cursor.next(templates.len()) else {
                    return Ok(PatternPlan::Complete(Outcome::Known(
                        PatternCheck::variant(declaration, check),
                    )));
                };
                let expected = self
                    .signatures
                    .types_mut()
                    .substitute(templates[type_index], &replacements)?;
                Ok(PatternPlan::Child {
                    pattern,
                    expected,
                    field: Some(type_index),
                    continuation: PatternContinuation::Variant {
                        cursor,
                        templates,
                        replacements,
                        declaration,
                        check,
                    },
                })
            }
        }
    }

    fn pattern_type_mismatch(
        &mut self,
        source: &SemanticSource<'_>,
        origin: OriginId,
        pattern_kind: &'static str,
        expected: TypeId,
        actual: Option<TypeId>,
    ) -> Result<Poison, BodyFlow> {
        let reason = if actual.is_some() {
            "typed_pattern"
        } else {
            "structural_form"
        };
        let mut data = BTreeMap::from([
            (
                Box::<str>::from("reason"),
                DiagnosticDataValue::from(reason),
            ),
            (
                Box::<str>::from("pattern_kind"),
                DiagnosticDataValue::from(pattern_kind),
            ),
            (
                Box::<str>::from("expected_type"),
                DiagnosticDataValue::from(self.format_type(expected)?),
            ),
        ]);
        if let Some(actual) = actual {
            data.insert(
                Box::<str>::from("actual_type"),
                DiagnosticDataValue::from(self.format_type(actual)?),
            );
        }
        self.type_error(
            source,
            origin,
            "PATTERN_TYPE_MISMATCH",
            "pattern type mismatch",
            data,
        )
    }

    pub(in super::super) fn match_search(
        &mut self,
        scrutinee: TypeId,
    ) -> Result<Option<branching::ArmSearch>, BodyFlow> {
        let owned_payloads = match self.signatures.types().ownership_root(scrutinee)? {
            Some(crate::OwnershipRoot::Optional { payload }) => Some([Some(payload), None]),
            Some(crate::OwnershipRoot::Result { payload, error }) => {
                Some([Some(payload), Some(error)])
            }
            _ => None,
        };
        let residual = self.failure_carrier(scrutinee)?;
        let roles = residual
            .and_then(|r| self.residual_match_roles(r.family))
            .map(|r| r.map(Clone::clone));
        if let Some(payloads) = owned_payloads {
            let supported = self.recorder.supports(CompileCapability::Typecheck(
                TypecheckCapability::AnalyzeInhabitance,
            ));
            if !supported {
                return Ok(None);
            }
            let mut heads = [Possibility::Possible; 2];
            for (head, ty) in heads.iter_mut().zip(payloads) {
                if let Some(ty) = ty
                    && self.inhabitance.classify(self.signatures, ty)? == Inhabitance::Uninhabited
                {
                    *head = Possibility::Impossible;
                }
            }
            return Ok(Some(branching::ArmSearch::new(
                branching::MatchDomain::Intrinsic {
                    roles,
                    heads,
                    analyzed: true,
                    carrier: true,
                },
            )));
        }
        if let (Some(residual), Some(roles)) = (residual, &roles)
            && let Some(search) = self.nested_residual_search(residual, roles)?
        {
            return Ok(Some(search));
        }
        Ok(self
            .flat_match_domain(scrutinee, residual, roles)?
            .map(branching::ArmSearch::new))
    }

    pub(in super::super) fn tuple_field_domain(
        &mut self,
        ty: TypeId,
    ) -> Result<Option<branching::MatchDomain>, BodyFlow> {
        let residual = self.failure_carrier(ty)?;
        if let Some(r) = residual
            && (self.signatures.types().ownership_root(ty)?.is_some()
                || self.failure_carrier(r.payload)?.is_some()
                || matches!(r.error, Some(ty) if self.failure_carrier(ty)?.is_some()))
        {
            return Ok(Some(branching::MatchDomain::Open));
        }
        let roles = residual
            .and_then(|r| self.residual_match_roles(r.family))
            .map(|r| r.map(Clone::clone));
        self.flat_match_domain(ty, residual, roles)
    }

    fn flat_match_domain(
        &mut self,
        scrutinee: TypeId,
        residual: Option<FailureCarrier>,
        roles: Option<[CanonicalTarget; 2]>,
    ) -> Result<Option<branching::MatchDomain>, BodyFlow> {
        let domain = if let (Some(residual), Some(roles)) = (residual, roles) {
            let mut heads = [Possibility::Possible; 2];
            let mut analyzed = false;
            for (head, ty) in heads
                .iter_mut()
                .zip([Some(residual.payload), residual.error])
            {
                if let Some(ty) = ty {
                    let (possibility, used) = self.match_type_possibility(ty)?;
                    *head = possibility;
                    analyzed |= used;
                }
            }
            branching::MatchDomain::Intrinsic {
                roles: Some(roles),
                heads,
                analyzed,
                carrier: false,
            }
        } else if let Some(domain) = self
            .match_domains
            .source_enums
            .get(self.signatures, scrutinee)?
        {
            if !self.recorder.supports(CompileCapability::Typecheck(
                TypecheckCapability::AnalyzeInhabitance,
            )) {
                return Ok(None);
            }
            branching::MatchDomain::Source(domain)
        } else if matches!(self.signatures.types().kind(scrutinee)?,
            TypeKind::Primitive(p) if p.integer_bounds().is_some()
                || FloatFormat::for_primitive(*p).is_some()
                || matches!(p, PrimitiveType::Bool | PrimitiveType::Str))
        {
            branching::MatchDomain::Literal
        } else {
            branching::MatchDomain::Open
        };
        Ok(Some(domain))
    }

    fn nested_residual_search(
        &mut self,
        carrier: FailureCarrier,
        roles: &[CanonicalTarget; 2],
    ) -> Result<Option<branching::ArmSearch>, BodyFlow> {
        let payloads = [Some(carrier.payload), carrier.error];
        let mut splits = [None, None];
        for (split, ty) in splits.iter_mut().zip(payloads) {
            if let Some(ty) = ty
                && let Some(inner) = self.failure_carrier(ty)?
                && let Some(roles) = self.residual_match_roles(inner.family)
            {
                *split = Some((roles.map(Clone::clone), inner));
            }
        }
        if splits.iter().all(Option::is_none) {
            return Ok(None);
        }

        let mut leaf = |ty: Option<TypeId>| -> Result<_, BodyFlow> {
            ty.map(|ty| {
                let (shallow, _) = self.match_domains.residual_head(
                    self.signatures,
                    self.inhabitance,
                    ty,
                    false,
                )?;
                Ok((ty, shallow))
            })
            .transpose()
        };
        let mut branches = [
            branching::ResidualBranch::Single(None),
            branching::ResidualBranch::Single(None),
        ];
        for ((branch, split), ty) in branches.iter_mut().zip(splits).zip(payloads) {
            *branch = match split {
                Some((roles, inner)) => branching::ResidualBranch::Split(
                    roles,
                    [leaf(Some(inner.payload))?, leaf(inner.error)?],
                ),
                None => branching::ResidualBranch::Single(leaf(ty)?),
            };
        }
        let option_roles = self
            .residual_match_roles(FailureFamily::Opt)
            .map(|rs| rs.map(Clone::clone));
        Ok(Some(branching::ArmSearch::nested(
            roles.clone(),
            branches,
            option_roles,
        )))
    }

    pub(in super::super) fn match_entry_possibility(
        &mut self,
        witness: Option<&PatternWitness>,
        required_tuples: &[TypeId],
    ) -> Result<(Possibility, bool), BodyFlow> {
        let (entry, mut analyzed) = match witness {
            Some(witness) => self.match_witness(witness)?,
            None => (Possibility::Unclassified, false),
        };
        if entry == Possibility::Unclassified
            && !required_tuples.is_empty()
            && self.recorder.supports(CompileCapability::Typecheck(
                TypecheckCapability::AnalyzeInhabitance,
            ))
        {
            // These subpatterns are conjunctive: one empty tuple rules out the arm.
            // An inhabited tuple alone does not establish that its fields match.
            for &ty in required_tuples {
                let (possible, used) = self.match_domains.residual_head(
                    self.signatures,
                    self.inhabitance,
                    ty,
                    true,
                )?;
                analyzed |= used;
                if possible == Possibility::Impossible {
                    return Ok((possible, analyzed));
                }
            }
        }
        Ok((entry, analyzed))
    }

    pub(in super::super) fn selected_variant_restriction(
        &mut self,
        pattern: &ValidatedMatchPattern<'_>,
    ) -> Result<VariantRestriction, BodyFlow> {
        let supported = self.recorder.supports(CompileCapability::Typecheck(
            TypecheckCapability::AnalyzeInhabitance,
        ));
        let mut result = VariantRestriction::None;
        if let Some(variants) = &pattern.requirements.selected_variants {
            use VariantRestriction as R;
            let mut stack = Vec::new();
            for requirement in variants {
                match requirement {
                    Requirement::Variant(ty, head) => {
                        if !matches!(result, R::Impossible) {
                            result.include(self.variant_possibility(*ty, head)?, supported);
                        }
                    }
                    Requirement::Begin => {
                        stack.push((result, R::Impossible));
                        result = R::None;
                    }
                    Requirement::Next | Requirement::End => {
                        let (prefix, previous) = stack.pop().expect("open pattern choice");
                        let any = match (previous, result) {
                            (R::None, _) | (_, R::None) => R::None,
                            (R::AnalyzedPossible, _) | (_, R::AnalyzedPossible) => {
                                R::AnalyzedPossible
                            }
                            (R::Undecided(c), _) | (_, R::Undecided(c)) => R::Undecided(c),
                            _ => R::Impossible,
                        };
                        if matches!(requirement, Requirement::Next) {
                            stack.push((prefix, any));
                            result = R::None;
                        } else {
                            result = match (prefix, any) {
                                (R::Impossible, _) | (_, R::Impossible) => R::Impossible,
                                (R::Undecided(c), _) | (_, R::Undecided(c)) => R::Undecided(c),
                                (R::AnalyzedPossible, _) | (_, R::AnalyzedPossible) => {
                                    R::AnalyzedPossible
                                }
                                _ => R::None,
                            };
                        }
                    }
                }
            }
        }
        Ok(result)
    }

    fn match_witness(&mut self, witness: &PatternWitness) -> Result<(Possibility, bool), BodyFlow> {
        match witness {
            PatternWitness::Value(ty) => self.match_type_possibility(*ty),
            PatternWitness::Variant(ty, head) => self.variant_possibility(*ty, head),
        }
    }

    pub(in super::super) fn match_type_possibility(
        &mut self,
        ty: TypeId,
    ) -> Result<(Possibility, bool), BodyFlow> {
        let analyze = self.recorder.supports(CompileCapability::Typecheck(
            TypecheckCapability::AnalyzeInhabitance,
        ));
        Ok(self
            .match_domains
            .residual_head(self.signatures, self.inhabitance, ty, analyze)?)
    }

    fn variant_possibility(
        &mut self,
        ty: TypeId,
        head: &CanonicalTarget,
    ) -> Result<(Possibility, bool), BodyFlow> {
        let analyze = self.recorder.supports(CompileCapability::Typecheck(
            TypecheckCapability::AnalyzeInhabitance,
        ));
        let payload = if let Some(carrier) = self.failure_carrier(ty)?
            && let Some([left, right]) = self.residual_match_roles(carrier.family)
        {
            if head == left {
                carrier.payload
            } else if head == right {
                let Some(error) = carrier.error else {
                    return Ok((Possibility::Possible, false));
                };
                error
            } else {
                return Ok((Possibility::Unclassified, false));
            }
        } else if let Some(fact) = self.match_domains.selected_source_variant(
            self.signatures,
            self.inhabitance,
            ty,
            head,
            analyze,
        )? {
            return Ok(fact);
        } else if let TypeKind::Nominal {
            head: NominalHead::Declaration(owner),
            ..
        } = self.signatures.types().kind(ty)?
            && matches!(self.signatures.declaration(owner), FactState::Known(DeclarationSignature::Enum { variants, .. }) if variants.as_ref() == std::slice::from_ref(head))
        {
            ty
        } else {
            return Ok((Possibility::Unclassified, false));
        };
        self.match_type_possibility(payload)
    }

    pub(in super::super) fn validate_match_coverage(
        &mut self,
        source: &SemanticSource<'_>,
        first: PatternId,
        coverage: branching::Coverage,
    ) -> Result<Outcome<()>, BodyFlow> {
        use branching::Coverage;
        let (pattern, code, message) = match coverage {
            Coverage::Exhaustive => return Ok(Outcome::Known(())),
            Coverage::Unreachable(pattern) => {
                (pattern, "MATCH_UNREACHABLE_ARM", "match arm is unreachable")
            }
            Coverage::NonExhaustive => (first, "MATCH_NON_EXHAUSTIVE", "match is non-exhaustive"),
            Coverage::Unknown(capability) => {
                self.demand_unimplemented(capability, source, self.pattern_origin(source, first)?);
                return Ok(Outcome::Unperformed);
            }
        };
        self.type_error(
            source,
            self.pattern_origin(source, pattern)?,
            code,
            message,
            BTreeMap::new(),
        )
        .map(Outcome::Poisoned)
    }

    fn match_variant_universe(
        &self,
        scrutinee: TypeId,
    ) -> Result<Option<[&CanonicalTarget; 2]>, BodyFlow> {
        Ok(self
            .failure_carrier(scrutinee)?
            .and_then(|carrier| self.residual_match_roles(carrier.family)))
    }

    fn residual_match_roles(&self, family: FailureFamily) -> Option<[&CanonicalTarget; 2]> {
        let [left, right] = match family {
            FailureFamily::Opt => [LanguageItem::OptSome, LanguageItem::OptNone],
            FailureFamily::Res => [LanguageItem::ResOk, LanguageItem::ResErr],
        };
        let items = self.signatures.language_items();
        Some([items.declaration(left)?, items.declaration(right)?])
    }

    pub(in super::super) fn pattern_origin(
        &self,
        source: &SemanticSource<'_>,
        pattern: PatternId,
    ) -> Result<OriginId, BodyFlow> {
        source
            .hir()
            .and_then(|hir| hir.body(pattern.body()).pattern(pattern))
            .map(eglur_hir::Pattern::origin)
            .ok_or(BodyFlow::Internal(BodyTypingError::WrongBodyPattern(
                pattern,
            )))
    }
}
