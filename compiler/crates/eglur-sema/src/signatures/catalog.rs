use crate::{DeclarationKind, ExternalDefId, ExternalNameEnvironment, ExternalSemanticOwner};

use super::{TrustedSignatureEnvironment, TrustedSignatureKind};

/// Names and declaration headers admitted together before any source is resolved.
pub struct TrustedDeclarations {
    names: ExternalNameEnvironment,
    signatures: TrustedSignatureEnvironment,
}

impl TrustedDeclarations {
    pub fn new(
        names: ExternalNameEnvironment,
        signatures: TrustedSignatureEnvironment,
    ) -> Result<Self, DeclarationBindingError> {
        validate_name_signatures(&names, &signatures)?;
        Ok(Self { names, signatures })
    }

    #[must_use]
    pub const fn names(&self) -> &ExternalNameEnvironment {
        &self.names
    }

    #[must_use]
    pub const fn signatures(&self) -> &TrustedSignatureEnvironment {
        &self.signatures
    }

    #[must_use]
    pub fn into_parts(self) -> (ExternalNameEnvironment, TrustedSignatureEnvironment) {
        (self.names, self.signatures)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DeclarationBindingError {
    MissingSignature(ExternalDefId),
    OrphanSignature(ExternalDefId),
    UnexpectedGeneralSignature(ExternalDefId),
    DeclarationKindMismatch(ExternalDefId),
}

fn validate_name_signatures(
    names: &ExternalNameEnvironment,
    signatures: &TrustedSignatureEnvironment,
) -> Result<(), DeclarationBindingError> {
    for declaration in names.declarations() {
        match declaration.semantic_owner() {
            ExternalSemanticOwner::General => {
                let signature = signatures.declaration(declaration.id()).ok_or_else(|| {
                    DeclarationBindingError::MissingSignature(declaration.id().clone())
                })?;
                if !matching_kinds(declaration.kind(), signature.kind()) {
                    return Err(DeclarationBindingError::DeclarationKindMismatch(
                        declaration.id().clone(),
                    ));
                }
            }
            ExternalSemanticOwner::TensorSource(_) => {
                if signatures.contains_id(declaration.id()) {
                    return Err(DeclarationBindingError::UnexpectedGeneralSignature(
                        declaration.id().clone(),
                    ));
                }
            }
        }
    }
    for signature in signatures.declarations() {
        let hidden_callable = signatures.is_hidden_callable(signature.id());
        if matches!(signature.kind(), TrustedSignatureKind::Impl { .. }) || hidden_callable {
            if names.declaration(signature.id()).is_some() {
                return Err(DeclarationBindingError::DeclarationKindMismatch(
                    signature.id().clone(),
                ));
            }
        } else {
            match names.declaration(signature.id()) {
                None => {
                    return Err(DeclarationBindingError::OrphanSignature(
                        signature.id().clone(),
                    ));
                }
                Some(declaration)
                    if !matches!(declaration.semantic_owner(), ExternalSemanticOwner::General) =>
                {
                    return Err(DeclarationBindingError::UnexpectedGeneralSignature(
                        signature.id().clone(),
                    ));
                }
                Some(_) => {}
            }
        }
    }
    Ok(())
}

fn matching_kinds(kind: DeclarationKind, signature: &TrustedSignatureKind) -> bool {
    matches!(
        (kind, signature),
        (
            DeclarationKind::Struct | DeclarationKind::OpaqueType,
            TrustedSignatureKind::Nominal { .. }
        ) | (DeclarationKind::Enum, TrustedSignatureKind::Enum { .. })
            | (DeclarationKind::Trait, TrustedSignatureKind::Trait { .. })
            | (
                DeclarationKind::Function | DeclarationKind::ExternFunction,
                TrustedSignatureKind::Callable { .. }
            )
            | (
                DeclarationKind::IntrinsicConstructor,
                TrustedSignatureKind::Constructor { .. }
            )
    )
}
