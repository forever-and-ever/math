//! One expansion per ternary division. See audits/ternary-landing.md.
//! Compile with integer overflow checks.

use std::mem::swap;

struct Row {
    source: usize,
    target: Option<usize>,
}

struct Reader {
    cycles: Vec<Vec<Row>>,
    cells: Vec<usize>,
    modulus: usize,
}

fn admissible(mut x: i32, r: i32, delay: u32) -> bool {
    for _ in 0..delay {
        let bit = x.rem_euclid(3);
        if bit == 2 {
            return false;
        }
        x = (x - bit) / r;
    }
    true
}

impl Reader {
    fn new(n: i32, r: i32, extra: u32) -> Self {
        let mut delay = 0;
        while (n + 1) % 3_i32.pow(delay + 1) == 0 {
            delay += 1;
        }
        let modulus = 3_i32.pow(delay + extra);
        let high = 3 * modulus;
        let shift = (0..=delay + extra).fold(0, |x, _| (1 + r * x).rem_euclid(high));
        let size = usize::try_from(modulus).unwrap();
        let index = |x: i32| usize::try_from(x.rem_euclid(modulus)).unwrap();
        let cells: Vec<_> = (0..modulus)
            .filter(|&x| admissible(x, r, delay))
            .map(index)
            .collect();
        let mut seen = vec![false; 3 * size];
        let mut lifts = vec![0; size];
        let mut cycles = Vec::new();
        for start in 0..high {
            if seen[usize::try_from(start).unwrap()] || !admissible(start, r, delay) {
                continue;
            }
            let mut cycle = Vec::new();
            let mut t = start;
            loop {
                let mark = usize::try_from(t).unwrap();
                assert!(!seen[mark]);
                seen[mark] = true;
                let next = (n * t + shift).rem_euclid(high);
                let source = index(next);
                lifts[source] += 1;
                let target = (t % r == 0 && admissible(t / r, r, delay)).then(|| index(t / r));
                cycle.push(Row { source, target });
                t = next;
                if t == start {
                    break;
                }
            }
            assert!(cycle.iter().any(|row| row.target.is_some()));
            cycles.push(cycle);
        }
        assert!(cells.iter().all(|&i| lifts[i] == 3));
        Self {
            cycles,
            cells,
            modulus: size,
        }
    }

    fn iterate(&self, debt: &[i32], after: &mut [i32]) {
        after.fill(i32::MIN);
        for cycle in &self.cycles {
            // At F(t), taking b = 1 costs −1 and continues at t/r.
            // Every smaller b is a move from F²(t) with one extra unit of debt.
            let step = |row: &Row, later: i32| row.target.map_or(later, |i| later.min(debt[i] - 1));
            let mut best = i32::MAX / 2;
            for row in cycle.iter().rev() {
                best = step(row, best + 1);
            }
            for row in cycle.iter().rev() {
                best = step(row, best + 1);
                after[row.source] = after[row.source].max(best);
            }
        }
    }

    fn certificate(&self, n: i32) -> Option<(u32, u32)> {
        let mut debt = vec![0; self.modulus];
        let mut after = debt.clone();
        for k in 1..=200 {
            self.iterate(&debt, &mut after);
            swap(&mut debt, &mut after);
            let loss = self.cells.iter().map(|&i| debt[i]).max().unwrap();
            let d = u32::try_from(loss.max(0)).unwrap();
            // Sufficient: |n|^ceil(qd/k) < 3^q. Neither logarithms nor big integers.
            if (1..=80).any(|q: u32| {
                u128::from(n.unsigned_abs()).saturating_pow((q * d).div_ceil(k)) < 3_u128.pow(q)
            }) {
                return Some((k, d));
            }
            if k >= 32 && self.cells.iter().all(|&i| debt[i] >= loss - 2) {
                break;
            }
        }
        None
    }
}

fn main() {
    for n in -32_i32..=32 {
        if n.abs() < 2 || n % 3 == 0 {
            continue;
        }
        for r in [-3, 3] {
            let result = (0..=11).find_map(|j| {
                let reader = Reader::new(n, r, j);
                reader.certificate(n).map(|(k, d)| (j, k, d))
            });
            let Some((j, k, d)) = result else {
                panic!("no certificate for {n} {r}")
            };
            println!("{n} {r} {j} {k} {d}");
        }
    }
}
