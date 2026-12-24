// ste.rs と同じロジック。Aeneas が f64 と zip・map・sum を扱えないので、値を分数にし、添字のループで書く
pub type Array2 = Vec<Vec<i64>>;

pub struct Ratio {
    pub num: u128,
    pub den: u128,
}

fn add(a: Ratio, b: Ratio) -> Ratio {
    Ratio {
        num: a.num * b.den + b.num * a.den,
        den: a.den * b.den,
    }
}

fn shape(a: &Array2) -> Vec<usize> {
    let mut result = vec![a.len()];
    let mut i = 0;
    while i < a.len() {
        result.push(a[i].len());
        i += 1;
    }
    result
}

// Aeneas に整数の abs のモデルが無いので、自分で書く
fn abs(x: i64) -> i64 {
    if x < 0 { -x } else { x }
}

fn element_smape(pred_value: i64, truth_value: i64) -> Ratio {
    let denominator = abs(pred_value) + abs(truth_value);

    if denominator == 0 {
        Ratio { num: 0, den: 1 }
    } else {
        Ratio {
            num: abs(pred_value - truth_value) as u128,
            den: denominator as u128,
        }
    }
}

fn smape(pred_row: &[i64], truth_row: &[i64]) -> Ratio {
    if pred_row.is_empty() {
        return Ratio { num: 0, den: 1 };
    }

    let mut sum = Ratio { num: 0, den: 1 };
    let mut i = 0;
    while i < pred_row.len() && i < truth_row.len() {
        sum = add(sum, element_smape(pred_row[i], truth_row[i]));
        i += 1;
    }

    Ratio {
        num: sum.num,
        den: sum.den * pred_row.len() as u128,
    }
}

pub fn ste(pred: &Array2, truth: &Array2) -> Ratio {
    if shape(pred) != shape(truth) {
        return Ratio { num: 1, den: 1 };
    }

    if pred.is_empty() {
        return Ratio { num: 0, den: 1 };
    }

    let mut sum = Ratio { num: 0, den: 1 };
    let mut i = 0;
    while i < pred.len() && i < truth.len() {
        sum = add(sum, smape(&pred[i], &truth[i]));
        i += 1;
    }

    Ratio {
        num: sum.num,
        den: sum.den * pred.len() as u128,
    }
}
