pub type Array2 = Vec<Vec<f64>>;

fn shape(a: &Array2) -> Vec<usize> {
    let mut result = vec![a.len()];
    result.extend(a.iter().map(|row| row.len()));
    result
}

fn element_smape(pred_value: f64, truth_value: f64) -> f64 {
    let denominator = pred_value.abs() + truth_value.abs();

    if denominator == 0.0 {
        0.0
    } else {
        (pred_value - truth_value).abs() / denominator
    }
}

fn smape(pred_row: &[f64], truth_row: &[f64]) -> f64 {
    if pred_row.is_empty() {
        return 0.0;
    }

    pred_row
        .iter()
        .zip(truth_row.iter())
        .map(|(&pred_value, &truth_value)| {
            element_smape(pred_value, truth_value)
        })
        .sum::<f64>()
        / pred_row.len() as f64
}

pub fn ste(pred: &Array2, truth: &Array2) -> f64 {
    if shape(pred) != shape(truth) {
        return 1.0;
    }

    if pred.is_empty() {
        return 0.0;
    }

    pred.iter()
        .zip(truth.iter())
        .map(|(pred_row, truth_row)| {
            smape(pred_row, truth_row)
        })
        .sum::<f64>()
        / pred.len() as f64
}
