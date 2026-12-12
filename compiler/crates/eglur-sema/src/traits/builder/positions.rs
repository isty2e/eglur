use std::collections::BTreeMap;

use eglur_hir::{EnumVariantPayload, GenericParameter, HirFile, ItemKind, OriginId, TypeRefId};

pub(super) fn contract_positions(hir: &HirFile) -> BTreeMap<OriginId, Vec<TypeRefId>> {
    let mut by_origin = BTreeMap::new();
    for (_, item) in hir.items() {
        let mut positions = Vec::new();
        match item.kind() {
            ItemKind::Function(value) => {
                append_bounds(&mut positions, &value.generic_parameters);
                positions.extend(value.parameters.iter().filter_map(|parameter| parameter.ty));
                positions.extend(value.return_type);
            }
            ItemKind::Extern(value) => {
                positions.extend(value.parameters.iter().filter_map(|parameter| parameter.ty));
                positions.extend(value.return_type);
            }
            ItemKind::Trait(value) => append_bounds(&mut positions, &value.generic_parameters),
            ItemKind::Struct(value) => append_bounds(&mut positions, &value.generic_parameters),
            ItemKind::Enum(value) => {
                append_bounds(&mut positions, &value.generic_parameters);
                for variant in &value.variants {
                    let variant_positions = match &variant.payload {
                        EnumVariantPayload::Absent => Vec::new(),
                        EnumVariantPayload::Tuple(types) => types.to_vec(),
                        EnumVariantPayload::Named(fields) => {
                            for field in fields.iter() {
                                by_origin.insert(field.origin, vec![field.ty]);
                            }
                            Vec::new()
                        }
                    };
                    by_origin.insert(variant.origin, variant_positions);
                }
            }
            ItemKind::TypeAlias(value) => {
                append_bounds(&mut positions, &value.generic_parameters);
                positions.push(value.value);
            }
            ItemKind::Const(value) => positions.push(value.ty),
            ItemKind::StorageField(value) => positions.push(value.ty),
            ItemKind::Property(value) => positions.push(value.ty),
            _ => {}
        }
        by_origin.insert(item.origin(), positions);
    }
    by_origin
}

fn append_bounds(positions: &mut Vec<TypeRefId>, parameters: &[GenericParameter]) {
    for parameter in parameters {
        positions.extend(parameter.bounds.iter().copied());
    }
}
