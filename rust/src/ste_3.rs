// ste_2.rs の値と計算を、桁数に上限の無い整数の分数にしたもの。どの桁でもあふれない。
// 入力は f64 のビット列（f64::to_bits）。f64 の値は、整数 × 2 の何乗と、ちょうど等しい

// 大きな整数。2^32 進で、下の桁から順に並べる
pub type Big = Vec<u32>;
pub type Array2 = Vec<Vec<u64>>;

pub struct Ratio {
    pub num: Big,
    pub den: Big,
}

const BASE: u64 = 4294967296; // 2^32

fn digit(a: &Big, i: usize) -> u64 {
    if i < a.len() { a[i] as u64 } else { 0 }
}

fn longer(a: usize, b: usize) -> usize {
    if a < b { b } else { a }
}

fn from_u64(x: u64) -> Big {
    let mut result = Vec::new();
    result.push((x % BASE) as u32);
    result.push((x / BASE) as u32);
    result
}

fn is_zero(a: &Big) -> bool {
    let mut zero = true;
    let mut i = 0;
    while i < a.len() {
        if a[i] != 0 {
            zero = false;
        }
        i += 1;
    }
    zero
}

// b × (2^32)^shift の、i 番目の桁
fn shifted_digit(b: &Big, shift: usize, i: usize) -> u64 {
    if i < shift { 0 } else { digit(b, i - shift) }
}

// a + b × m × (2^32)^shift
fn add_mul(a: &Big, b: &Big, m: u32, shift: usize) -> Big {
    let mut result = Vec::new();
    let mut carry: u64 = 0;
    let length = longer(a.len(), shift + b.len());
    let mut i = 0;
    while i < length {
        // (2^32 - 1) + (2^32 - 1)^2 + (2^32 - 1) は、2^64 より小さい
        let total = digit(a, i) + shifted_digit(b, shift, i) * (m as u64) + carry;
        result.push((total % BASE) as u32);
        carry = total / BASE;
        i += 1;
    }
    if carry != 0 {
        result.push(carry as u32);
    }
    result
}

fn add(a: &Big, b: &Big) -> Big {
    add_mul(a, b, 1, 0)
}

fn mul(a: &Big, b: &Big) -> Big {
    let mut result = Vec::new();
    let mut i = 0;
    while i < b.len() {
        result = add_mul(&result, a, b[i], i);
        i += 1;
    }
    result
}

// a - b と、足りなかったか
fn sub(a: &Big, b: &Big) -> (Big, bool) {
    let mut result = Vec::new();
    let mut borrow: u64 = 0;
    let length = longer(a.len(), b.len());
    let mut i = 0;
    while i < length {
        let total = BASE + digit(a, i) - digit(b, i) - borrow;
        result.push((total % BASE) as u32);
        borrow = if total < BASE { 1 } else { 0 };
        i += 1;
    }
    (result, borrow == 1)
}

fn abs_diff(a: &Big, b: &Big) -> Big {
    let (result, short) = sub(a, b);
    if short { sub(b, a).0 } else { result }
}

fn double(a: Big, times: u64) -> Big {
    let mut result = a;
    let mut i = 0;
    while i < times {
        result = add(&result, &result);
        i += 1;
    }
    result
}

// f64 のビット列を、符号（負か）、整数 m、指数 e に分ける。値は ±m × 2^e / 2^1075
fn decode(bits: u64) -> (bool, u64, u64) {
    let negative = bits / 9223372036854775808 == 1; // 2^63
    let exponent = (bits / 4503599627370496) % 2048; // 2^52、2^11
    let fraction = bits % 4503599627370496;
    // 無限大と NaN は、数でないので止まる
    assert!(exponent != 2047);
    if exponent == 0 {
        (negative, fraction, 1)
    } else {
        (negative, fraction + 4503599627370496, exponent)
    }
}

fn element_smape(pred_value: u64, truth_value: u64) -> Ratio {
    let (pred_negative, pred_m, pred_e) = decode(pred_value);
    let (truth_negative, truth_m, truth_e) = decode(truth_value);
    // 2 つの値を、小さいほうの指数にそろえる。残りの 2 の何乗かは、分母と分子で打ち消し合う
    let least = if pred_e < truth_e { pred_e } else { truth_e };
    let pred_abs = double(from_u64(pred_m), pred_e - least);
    let truth_abs = double(from_u64(truth_m), truth_e - least);
    let denominator = add(&pred_abs, &truth_abs);

    if is_zero(&denominator) {
        Ratio { num: from_u64(0), den: from_u64(1) }
    } else if pred_negative == truth_negative {
        Ratio { num: abs_diff(&pred_abs, &truth_abs), den: denominator }
    } else {
        Ratio { num: add(&pred_abs, &truth_abs), den: denominator }
    }
}

fn add_ratio(a: &Ratio, b: &Ratio) -> Ratio {
    Ratio {
        num: add(&mul(&a.num, &b.den), &mul(&a.den, &b.num)),
        den: mul(&a.den, &b.den),
    }
}

fn shape(a: &Array2) -> Vec<usize> {
    let mut result = Vec::new();
    result.push(a.len());
    let mut i = 0;
    while i < a.len() {
        result.push(a[i].len());
        i += 1;
    }
    result
}

fn smape(pred_row: &Vec<u64>, truth_row: &Vec<u64>) -> Ratio {
    let mut sum = Ratio { num: from_u64(0), den: from_u64(1) };
    if pred_row.len() == 0 {
        return sum;
    }
    let mut i = 0;
    while i < pred_row.len() && i < truth_row.len() {
        sum = add_ratio(&sum, &element_smape(pred_row[i], truth_row[i]));
        i += 1;
    }
    Ratio { num: sum.num, den: mul(&sum.den, &from_u64(pred_row.len() as u64)) }
}

pub fn ste(pred: &Array2, truth: &Array2) -> Ratio {
    if shape(pred) != shape(truth) {
        return Ratio { num: from_u64(1), den: from_u64(1) };
    }
    let mut sum = Ratio { num: from_u64(0), den: from_u64(1) };
    if pred.len() == 0 {
        return sum;
    }
    let mut i = 0;
    while i < pred.len() && i < truth.len() {
        sum = add_ratio(&sum, &smape(&pred[i], &truth[i]));
        i += 1;
    }
    Ratio { num: sum.num, den: mul(&sum.den, &from_u64(pred.len() as u64)) }
}
