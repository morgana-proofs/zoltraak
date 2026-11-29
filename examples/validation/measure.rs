use serde::Serialize;
use std::collections::BTreeMap;
use std::time::Instant;

#[derive(Clone, Copy, Default, Serialize)]
pub struct Sample {
    pub wall_ms: f64,
}
pub type Stages = BTreeMap<&'static str, Sample>;

pub struct Clock {
    wall: Instant,
}
impl Clock {
    pub fn start() -> Self {
        Self {
            wall: Instant::now(),
        }
    }
    pub fn elapsed(self) -> Sample {
        let wall_ms = self.wall.elapsed().as_secs_f64() * 1e3;
        Sample { wall_ms }
    }
}

pub fn run<T>(
    repeats: usize,
    mut prove: impl FnMut() -> (T, Stages),
    mut verify: impl FnMut(&T),
) -> (T, serde_json::Value) {
    let (warm, _) = prove();
    verify(&warm);
    drop(warm);
    let mut samples = Vec::new();
    let mut last = None;
    for _ in 0..repeats {
        drop(last.take());
        let (out, mut stages) = prove();
        let clock = Clock::start();
        verify(&out);
        stages.insert("verify_and_authenticate", clock.elapsed());
        samples.push(stages);
        last = Some(out);
    }
    let names = samples[0].keys().copied().collect::<Vec<_>>();
    let median = |mut v: Vec<f64>| {
        v.sort_by(f64::total_cmp);
        v[v.len() / 2]
    };
    let summary = names
        .iter()
        .map(|&name| {
            let wall = samples.iter().map(|s| s[name].wall_ms).collect::<Vec<_>>();
            (
                name,
                serde_json::json!({"wall_median_ms":median(wall.clone()),
            "wall_min_ms":wall.iter().copied().fold(f64::INFINITY,f64::min),
            "wall_max_ms":wall.iter().copied().fold(0.0,f64::max)}),
            )
        })
        .collect::<BTreeMap<_, _>>();
    (
        last.unwrap(),
        serde_json::json!({"samples":samples,"summary":summary}),
    )
}
