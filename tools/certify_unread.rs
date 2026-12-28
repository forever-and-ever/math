//! The switch test of audits/unread-bits.md. Compile with overflow checks.

const BITS: usize = 24;

/// The register holds the unread address times b^(remaining length − 1).
/// A switch adds the odd unit now and forces two ordinary digits later.
struct Switch {
    delay: usize,
    unit: i64,
}

impl Switch {
    fn finish(&self, x: i64, zeros: u32, powers: &[i64]) -> bool {
        if zeros == 0 {
            return true;
        }
        let (&weight, rest) = powers.split_last().expect("pending digit beyond the word");
        let read = |y: i64, mask: u32| {
            let bit = y.rem_euclid(2);
            (bit == 0 || mask & 1 == 0) && self.finish((y - bit * weight) / 2, mask >> 1, rest)
        };
        read(x, zeros)
            || (powers.len() >= self.delay + 2
                && read(x + self.unit * weight, zeros | (3 << self.delay)))
    }

    /// The first switch is at index zero. The first forced zero is at delay.
    fn fits(&self, word: u32, powers: &[i64]) -> bool {
        if powers.len() < self.delay + 2 {
            return false;
        }
        let mut x = 0;
        for (&weight, i) in powers.iter().zip((0..powers.len()).rev()) {
            x = 2 * x + i64::from((word >> i) & 1) * weight;
        }
        let (&weight, rest) = powers.split_last().unwrap();
        x += self.unit * weight;
        self.finish(
            (x - x.rem_euclid(2) * weight) / 2,
            (3 << self.delay) >> 1,
            rest,
        )
    }
}

/// Edges are words, low bit first. Keep only edges having both a predecessor
/// and a successor, to a fixed point. Disjoint cycles need no further lifts.
fn branching_core(mut edges: Vec<u32>, high: u32) -> Vec<u32> {
    let mut next = Vec::with_capacity(edges.len());
    loop {
        let has = |e| edges.binary_search(&e).is_ok();
        for &e in &edges {
            let before = (e % high) << 1;
            let after = e >> 1;
            if (has(before) || has(before + 1)) && (has(after) || has(after + high)) {
                next.push(e);
            }
        }
        if next.len() == edges.len() {
            return if edges.iter().any(|&e| has(e ^ high)) {
                edges
            } else {
                Vec::new()
            };
        }
        std::mem::swap(&mut edges, &mut next);
        next.clear();
    }
}

/// Lift both the unit and the words. An edge survives only if its two
/// shorter windows survived and this lift still has no switch.
fn depth(delay: usize, unit: u32, edges: &[u32], powers: &[i64], n: usize) -> usize {
    assert!(n <= powers.len(), "branch at the precision limit");
    let high = 1 << (n - 1);
    let mut last = n;
    for lift in [unit, unit + high] {
        let test = Switch {
            delay,
            unit: lift.into(),
        };
        let mut keep = Vec::new();
        for top in [0, high] {
            for &e in edges {
                let word = top + e;
                if edges.binary_search(&(word >> 1)).is_ok() && !test.fits(word, &powers[..n]) {
                    keep.push(word);
                }
            }
        }
        let core = branching_core(keep, high);
        if !core.is_empty() {
            last = last.max(depth(delay, lift, &core, powers, n + 1));
        }
    }
    last
}

fn main() {
    for b in [3_i64, -3] {
        let powers: [i64; BITS] = std::array::from_fn(|j| b.pow(j.try_into().unwrap()));
        print!("b={b}, depths at orders 2 through 9:");
        for a in 2..=9 {
            print!(" {}", depth(a - 1, 1, &[0, 1], &powers, 2));
        }
        println!();
    }
}
