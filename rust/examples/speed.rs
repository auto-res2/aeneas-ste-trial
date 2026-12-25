// 合成のデータで、ste_3 の時間と、f64 でそのまま計算した値との差を見る
use ste::ste_3::{decode, ste, Array2, Big};

fn next(state: &mut u64) -> f64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    (*state >> 11) as f64 / (1u64 << 53) as f64
}

fn plain(p: &[Vec<f64>], t: &[Vec<f64>]) -> f64 {
    let row = |a: &Vec<f64>, b: &Vec<f64>| {
        a.iter().zip(b).map(|(x, y)| {
            let d = x.abs() + y.abs();
            if d == 0.0 { 0.0 } else { (x - y).abs() / d }
        }).sum::<f64>() / a.len() as f64
    };
    p.iter().zip(t).map(|(a, b)| row(a, b)).sum::<f64>() / p.len() as f64
}

// 上の桁だけで、分数を f64 にする
fn value(num: &Big, den: &Big) -> f64 {
    let top = den.iter().rposition(|&d| d != 0).unwrap();
    let part = |a: &Big| (0..4).filter(|k| *k <= top).map(|k| {
        *a.get(top - k).unwrap_or(&0) as f64 * 2f64.powi(-32 * k as i32)
    }).sum::<f64>();
    part(num) / part(den)
}

fn values(a: &[Vec<f64>]) -> Array2 {
    a.iter().map(|r| r.iter().map(|x| decode(x.to_bits())).collect()).collect()
}

fn main() {
    let mut state = 88172645463325252u64;
    for (species, steps) in [(3, 50), (10, 50), (10, 100), (10, 300), (10, 1000), (30, 300)] {
        // 濃度は 10^-9 から 10^3 まで。負の値、0、0 どうしも混ぜる
        let mut make = || -> Vec<Vec<f64>> {
            (0..species).map(|_| (0..steps).map(|_| {
                let x = 10f64.powf(next(&mut state) * 12.0 - 9.0);
                let kind = next(&mut state);
                if kind < 0.05 { 0.0 } else if kind < 0.1 { -x } else { x }
            }).collect()).collect()
        };
        let (p, t) = (make(), make());
        let (pb, tb) = (values(&p), values(&t));
        let started = std::time::Instant::now();
        let r = ste(&pb, &tb);
        let seconds = started.elapsed().as_secs_f64();
        println!("SPEED species={species} steps={steps} {seconds:.3}s 桁(u32)={} 差={:.1e}",
            r.den.len(), (value(&r.num, &r.den) - plain(&p, &t)).abs());
    }
    // 同じ値なら 0、形が違えば 1
    let a = values(&[vec![1.5, 0.0]]);
    let same = ste(&a, &a);
    let other = ste(&a, &values(&[vec![0.0]]));
    println!("SPEED 同じ値={} 形が違う={}", value(&same.num, &same.den), value(&other.num, &other.den));
}
