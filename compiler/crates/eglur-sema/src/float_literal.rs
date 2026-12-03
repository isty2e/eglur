use std::borrow::Cow;
use std::fmt::Write;

use rustc_apfloat::ieee::{BFloat, Half};
use rustc_apfloat::{Float, Round};

use crate::PrimitiveType;

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum FloatLiteralValue {
    F16(u16),
    Bf16(u16),
    F32(u32),
    F64(u64),
}

#[derive(Clone, Copy)]
pub(crate) enum FloatFormat {
    F16,
    Bf16,
    F32,
    F64,
}

#[derive(Debug, Eq, PartialEq)]
pub(crate) enum FloatLiteralError {
    Invalid,
    Overflow,
}

impl FloatFormat {
    pub(crate) fn for_primitive(primitive: PrimitiveType) -> Option<Self> {
        match primitive {
            PrimitiveType::F16 => Some(Self::F16),
            PrimitiveType::Bf16 => Some(Self::Bf16),
            PrimitiveType::F32 => Some(Self::F32),
            PrimitiveType::F64 => Some(Self::F64),
            _ => None,
        }
    }

    pub(crate) fn parse(self, spelling: &str) -> Result<FloatLiteralValue, FloatLiteralError> {
        // A binary64 midpoint has a decimal coefficient no larger than a
        // 54-bit integer times 5^1075. Midpoints for the other formats fit in
        // 128 significant decimal digits.
        let digits = match self {
            Self::F64 => 800,
            _ => 128,
        };
        let decimal = bounded_decimal(spelling, digits)?;

        match self {
            Self::F16 => narrow_bits::<Half>(&decimal).map(FloatLiteralValue::F16),
            Self::Bf16 => narrow_bits::<BFloat>(&decimal).map(FloatLiteralValue::Bf16),
            Self::F32 => {
                let value: f32 = decimal.parse().map_err(|_| FloatLiteralError::Invalid)?;
                value
                    .is_finite()
                    .then(|| FloatLiteralValue::F32(value.to_bits()))
                    .ok_or(FloatLiteralError::Overflow)
            }
            Self::F64 => {
                let value: f64 = decimal.parse().map_err(|_| FloatLiteralError::Invalid)?;
                value
                    .is_finite()
                    .then(|| FloatLiteralValue::F64(value.to_bits()))
                    .ok_or(FloatLiteralError::Overflow)
            }
        }
    }
}

fn narrow_bits<F: Float>(decimal: &str) -> Result<u16, FloatLiteralError> {
    let value = F::from_str_r(decimal, Round::NearestTiesToEven)
        .map_err(|_| FloatLiteralError::Invalid)?
        .value;
    if value.is_infinite() {
        return Err(FloatLiteralError::Overflow);
    }
    Ok(u16::try_from(value.to_bits()).expect("16-bit float format"))
}

// Keep enough digits to represent every rounding boundary. Beyond that prefix
// only the distinction between an exact tie and a nonzero tail can matter.
fn bounded_decimal(spelling: &str, limit: usize) -> Result<Cow<'_, str>, FloatLiteralError> {
    if spelling.len() <= limit {
        return Ok(if spelling.contains('_') {
            Cow::Owned(spelling.replace('_', ""))
        } else {
            Cow::Borrowed(spelling)
        });
    }

    let (mantissa, exponent) = spelling.split_once(['e', 'E']).unwrap_or((spelling, ""));
    let mut coefficient = String::with_capacity(limit + 8);
    let mut before_point = 0_i128;
    let mut leading_zeros = 0_i128;
    let mut past_point = false;
    let mut sticky = false;
    for byte in mantissa.bytes() {
        match byte {
            b'_' => continue,
            b'.' if !past_point => {
                past_point = true;
                continue;
            }
            b'0'..=b'9' => {}
            _ => return Err(FloatLiteralError::Invalid),
        }
        before_point += i128::from(!past_point);
        if coefficient.is_empty() && byte == b'0' {
            leading_zeros += 1;
        } else if coefficient.len() < limit {
            coefficient.push(char::from(byte));
        } else {
            sticky |= byte != b'0';
        }
    }
    if coefficient.is_empty() {
        return Ok(Cow::Borrowed("0"));
    }
    if sticky {
        coefficient.push('1');
    }

    let magnitude = exponent.trim_start_matches(['+', '-']);
    let mut power = 0_i128;
    for byte in magnitude.bytes().filter(|&b| b != b'_') {
        if !byte.is_ascii_digit() {
            return Err(FloatLiteralError::Invalid);
        }
        power = power
            .saturating_mul(10)
            .saturating_add(i128::from(byte - b'0'));
    }
    if exponent.starts_with('-') {
        power = -power;
    }

    let power = power.saturating_add(before_point - leading_zeros - coefficient.len() as i128);
    // With at most 801 digits, either clamp endpoint is already beyond every
    // supported format. Clamp after compensation for the written decimal point.
    write!(coefficient, "e{}", power.clamp(-4096, 4096)).expect("writing to a String");
    Ok(Cow::Owned(coefficient))
}

#[cfg(test)]
mod tests {
    use super::{FloatFormat::*, FloatLiteralError::Overflow, FloatLiteralValue as V};

    #[test]
    fn nearest_even_uses_the_target_precision() {
        for (format, midpoint, lower, upper) in [
            (F16, "1.00048828125", V::F16(0x3c00), V::F16(0x3c01)),
            (Bf16, "1.00390625", V::Bf16(0x3f80), V::Bf16(0x3f81)),
            (
                F32,
                "1.000000059604644775390625",
                V::F32(0x3f80_0000),
                V::F32(0x3f80_0001),
            ),
            (
                F64,
                "1.00000000000000011102230246251565404236316680908203125",
                V::F64(1.0f64.to_bits()),
                V::F64(1.0f64.to_bits() + 1),
            ),
        ] {
            assert_eq!(format.parse(midpoint), Ok(lower));
            assert_eq!(
                format.parse(&format!("{midpoint}{}1", "0".repeat(2000))),
                Ok(upper)
            );
            let below = format!("{}4{}", &midpoint[..midpoint.len() - 1], "9".repeat(2000));
            assert_eq!(format.parse(&below), Ok(lower));
        }

        assert_eq!(F16.parse("1.00146484375"), Ok(V::F16(0x3c02)));
    }

    #[test]
    fn only_a_rounded_infinity_overflows() {
        for (format, finite, infinite, largest) in [
            (F16, "6_5_5_1_9.9_9", "65520.0", V::F16(0x7bff)),
            (
                Bf16,
                "339617752923046005526922703901628039167.0",
                "339617752923046005526922703901628039168.0",
                V::Bf16(0x7f7f),
            ),
            (
                F32,
                "340282356779733661637539395458142568447.0",
                "340282356779733661637539395458142568448.0",
                V::F32(f32::MAX.to_bits()),
            ),
            (
                F64,
                "1.7976931348623158e308",
                "1.7976931348623159e308",
                V::F64(f64::MAX.to_bits()),
            ),
        ] {
            assert_eq!(format.parse(finite), Ok(largest));
            assert_eq!(format.parse(infinite), Err(Overflow));
        }
    }

    #[test]
    fn subnormals_and_underflow_are_finite() {
        assert_eq!(F16.parse("0.0000000298023223876953125"), Ok(V::F16(0)));
        assert_eq!(F16.parse("0.00000002980232238769531251"), Ok(V::F16(1)));
        assert_eq!(F16.parse("0.0000610053539276123046875"), Ok(V::F16(0x0400)));
        assert_eq!(Bf16.parse("9.18355e-41"), Ok(V::Bf16(1)));
        assert_eq!(F32.parse("1.40129846e-45"), Ok(V::F32(1)));
        assert_eq!(F64.parse("2.4703282292062327e-324"), Ok(V::F64(0)));
        assert_eq!(F64.parse("2.4703282292062328e-324"), Ok(V::F64(1)));
    }

    #[test]
    fn long_mantissa_and_exponent_compensate_before_rounding() {
        let zeros = "0".repeat(100_000);
        let nines = "9".repeat(100_000);
        for (format, zero, one) in [
            (F16, V::F16(0), V::F16(0x3c00)),
            (Bf16, V::Bf16(0), V::Bf16(0x3f80)),
            (F32, V::F32(0), V::F32(1.0f32.to_bits())),
            (F64, V::F64(0), V::F64(1.0f64.to_bits())),
        ] {
            assert_eq!(format.parse(&format!("1{zeros}.0e-100_000")), Ok(one));
            assert_eq!(format.parse(&format!("0.{zeros}1E+100_001")), Ok(one));
            assert_eq!(format.parse(&format!("0.0e+{nines}")), Ok(zero));
            assert_eq!(format.parse(&format!("1.0e-{nines}")), Ok(zero));
            assert_eq!(format.parse(&format!("1.0e+{nines}")), Err(Overflow));
        }
    }
}
