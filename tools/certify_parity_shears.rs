//! Congruence descent for x+1 and q/(2x). See audits/parity-shears.md.
//! Compile with -C overflow-checks=yes.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

const GRID: usize = 200_000;

// All moduli are powers of the same odd prime. The second chart has
// representatives (1, pz) with z modulo m/p.
#[derive(Clone, Copy)]
struct Level {
    p: usize,
    m: usize,
}

impl Level {
    fn index(self, a: usize, b: usize) -> usize {
        let Self { p, m } = self;
        let inverse = |x: usize| {
            assert_ne!(x % p, 0);
            let mut r = 1;
            let mut u = x % m;
            let mut n = m - m / p - 1;
            while n > 0 {
                if n % 2 == 1 {
                    r = r * u % m;
                }
                u = u * u % m;
                n /= 2;
            }
            r
        };
        if b % p != 0 {
            a % m * inverse(b) % m
        } else {
            m + (b % m / p) * inverse(a) % (m / p)
        }
    }

    fn lift(self, i: usize) -> (usize, usize) {
        if i < self.m {
            (i, 1)
        } else {
            (1, self.p * (i - self.m))
        }
    }
}

// A word reaches two units with final height at most (xa + yb)/GRID.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Price(usize, usize);

struct Atlas {
    q: usize,
    level: Level,
    rows: Vec<Vec<Price>>,
}

impl Atlas {
    fn build(q: usize, depth: u32) -> Self {
        let p = (2..=q).find(|d| q % d == 0).expect("nontrivial base");
        assert!(q == p || q == p * p);
        let mut rows: Vec<Vec<Price>> = Vec::new();
        for e in 1..=depth {
            let m = q.pow(e);
            let level = Level { p, m };
            let mut heap = BinaryHeap::new();
            // Prepending a same-level move never decreases this priority,
            // even for the reciprocal at q = p² (17² > 2 · 12²).
            let weight = |x, y| 12 * p * x + 17 * y;
            for z in 0..m {
                if z % p != 0 {
                    heap.push(Reverse((weight(GRID, q * GRID), z, Price(GRID, q * GRID))));
                }
                if e > 1 && z % q == 0 {
                    let lower = Level { p, m: m / q };
                    for &Price(x, y) in &rows[lower.index(1, 2 * z / q)] {
                        let a = (34 * y).div_ceil(24 * q);
                        let b = (17 * x).div_ceil(24);
                        heap.push(Reverse((weight(a, b), z, Price(a, b))));
                    }
                }
            }
            rows = vec![Vec::new(); m + m / p];
            while let Some(Reverse((_, i, price @ Price(x, y)))) = heap.pop() {
                let row = &mut rows[i];
                if row.iter().any(|&Price(u, v)| u <= x && v <= y) {
                    continue;
                }
                row.push(price);
                let (a, b) = level.lift(i);
                let mut prepend = |s, t, u, v| {
                    if u + v <= 10 * q * GRID {
                        heap.push(Reverse((weight(u, v), level.index(s, t), Price(u, v))));
                    }
                };
                prepend(a + m - b, b, x, x + y);
                prepend(a, b + 2 * m - 2 * a, x + 2 * y, y);
                if q == p * p && a % p == 0 && a % q != 0 {
                    // The reciprocal divided by p preserves this level.
                    prepend(
                        p * b,
                        2 * (a / p),
                        (34 * y).div_ceil(24 * p),
                        (17 * p * x).div_ceil(24),
                    );
                }
            }
        }
        Self {
            q,
            level: Level { p, m: q.pow(depth) },
            rows,
        }
    }

    fn prices(&self, a: usize, b: usize) -> &[Price] {
        &self.rows[self.level.index(a, b)]
    }

    fn probe(&self, prefix: Prefix, gap: &mut Gap) -> bool {
        let Prefix {
            residue: (x, y),
            modulus,
            upper: [a, b],
            lower: [c, d],
            scale,
        } = prefix;
        let q = self.q;
        for &Price(u, v) in self.prices(x, y) {
            let u = u as u128;
            let v = v as u128;
            let first = (u * a + v * c).div_ceil(scale);
            let second = (u * b + v * d).div_ceil(scale);
            if gap.exclude(first, second, q) {
                return true;
            }
        }
        if modulus == self.level.m {
            return false;
        }
        // Try U^i L^j U^k followed by one full division. Only the
        // resulting half-line exclusions, not the search limits, matter.
        let bound = if q == 7 { 2 } else { 4 };
        for i in 0..=if q == 7 { 2 } else { 6 } {
            let r = (x + i * y) % modulus;
            let a = a + i as u128 * c;
            let b = b + i as u128 * d;
            for j in usize::from(i != 0)..=bound {
                let s = (y + 2 * j * r) % modulus;
                if s % self.level.p == 0 {
                    continue;
                }
                let c = c + (2 * j) as u128 * a;
                let d = d + (2 * j) as u128 * b;
                for k in 0..q * (1 + bound / 2) {
                    if (r + k * s) % q != 0 {
                        continue;
                    }
                    let step = Prefix {
                        residue: (s % (modulus / q), 2 * ((r + k * s) / q) % (modulus / q)),
                        modulus: modulus / q,
                        upper: [17 * q as u128 * c, 17 * q as u128 * d],
                        lower: [34 * (a + k as u128 * c), 34 * (b + k as u128 * d)],
                        scale: scale * 24 * q as u128,
                    };
                    if self.probe(step, gap) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn shallow(&self, cut: usize) -> Vec<usize> {
        let q = self.q;
        let Level { p, m } = self.level;
        let mut modulus = m;
        // A height-preserving turn gives second coordinate
        // 1 + (q-1)(z-1)/q². If it loses the unit, require strict descent instead.
        let mut pending: Vec<_> = (1..m)
            .filter(|z| z % p != 0 && (z % (q * q) != 1 || z % (p * q * q) == 1 + q * q))
            .collect();
        let mut counts = Vec::new();
        for _ in 0..=3 {
            counts.push(pending.len());
            let mut next = Vec::new();
            for z in pending {
                if modulus >= cut && (z + 1) % cut == 0 {
                    continue;
                }
                let start = Prefix {
                    residue: (z, 1),
                    modulus,
                    upper: [1, 0],
                    lower: [0, 1],
                    scale: 1,
                };
                let mut gap = Gap {
                    lo: (0, 1),
                    hi: (1, 0),
                };
                if !self.probe(start, &mut gap) {
                    next.extend((0..q).map(|j| z + j * modulus));
                }
            }
            if next.is_empty() {
                return counts;
            }
            pending = next;
            modulus *= q;
        }
        panic!(
            "q={q}: {} uncovered, first {}",
            pending.len() / q,
            pending[0]
        );
    }

    fn deep(&self, cut: usize) -> usize {
        let q = self.q;
        let m = self.level.m;
        let bound = (q - 1) * GRID;
        let exits: Vec<_> = returns(q)
            .into_iter()
            .filter(|f| cut > q.pow(4) || (f + 1) * (q - 1) <= q.pow(4))
            .collect();
        assert!(!exits.is_empty());
        for t in 1..m {
            if t % (q * q) == 0 {
                continue;
            }
            if exits.iter().any(|f| {
                self.prices(1 + (f + 1) * t, 1 + f * t)
                    .iter()
                    .any(|&Price(x, y)| x + y < bound)
            }) {
                continue;
            }
            // One more lift permits U^(q-1) and a division after the exit.
            assert_eq!(t % q, 0, "q={q}, t={t}");
            for j in 0..q {
                let u = t + j * m;
                assert!(
                    exits.iter().any(|f| {
                        let b = 1 + f * u;
                        self.prices(b, 2 * (b + u / q))
                            .iter()
                            .any(|&Price(x, y)| 17 * (x + 2 * y) < 24 * bound)
                    }),
                    "q={q}, u={u}"
                );
            }
        }
        exits.len()
    }
}

// The two rows divided by scale majorize the action on positive inputs.
struct Prefix {
    residue: (usize, usize),
    modulus: usize,
    upper: [u128; 2],
    lower: [u128; 2],
    scale: u128,
}

// Closed interval of real ratios on which no strict improvement is proved.
struct Gap {
    lo: (u128, u128),
    hi: (u128, u128),
}

fn less((x, y): (u128, u128), (z, w): (u128, u128)) -> bool {
    x * w < z * y
}

impl Gap {
    fn exclude(&mut self, a: u128, b: u128, q: usize) -> bool {
        let x = GRID as u128;
        let y = x * q as u128;
        if a <= x && b <= y {
            return a < x || b < y;
        }
        if a > x && b < y && less(self.lo, (y - b, a - x)) {
            self.lo = (y - b, a - x);
        }
        if a < x && b > y && less((b - y, x - a), self.hi) {
            self.hi = (b - y, x - a);
        }
        less(self.hi, self.lo)
    }
}

fn returns(q: usize) -> Vec<usize> {
    let mut exits = Vec::new();
    for r in (1..q).step_by(2) {
        for j in (1..=q - r).rev().step_by(r) {
            for middle in (1..=q * r).rev().step_by(2 * j) {
                for h in (1..=q * j).rev().step_by(middle) {
                    if q * (middle - 1) % (2 * h) != 0 {
                        continue;
                    }
                    let word = [
                        (h - 1, q * (middle - 1) / (2 * h)),
                        ((q * j - h) / middle, (q * r - middle) / (2 * j)),
                        ((q - j) / r, (q - r) / 2),
                    ];
                    // Each pair U^i V^k contributes one denominator q.
                    let [mut a, mut b, mut c, mut d] = [1, 0, 0, 1];
                    for (i, k) in word {
                        a += i * c;
                        b += i * d;
                        c = q * c + 2 * k * a;
                        d = q * d + 2 * k * b;
                        a *= q;
                        b *= q;
                    }
                    if c % q == 0 {
                        let f = c / q;
                        let n = q.pow(4);
                        assert_eq!(
                            [a, b, c, d],
                            [q * (f + 1), q * (n - f - 1), q * f, q * (n - f)]
                        );
                        exits.push(f);
                    }
                    if middle == 1 {
                        break;
                    }
                }
            }
        }
    }
    exits.sort_unstable();
    exits.dedup();
    exits
}

fn main() {
    for (q, depth) in [
        (7usize, 7),
        (9, 6),
        (11, 5),
        (13, 4),
        (17, 4),
        (19, 4),
        (23, 4),
        (25, 4),
        (29, 4),
        (31, 4),
    ] {
        let atlas = Atlas::build(q, depth);
        let cut = q.pow(if q == 7 { 6 } else { 4 });
        let counts = atlas.shallow(cut);
        let exits = atlas.deep(cut);
        println!("{q}: shallow {counts:?}, deep {exits} exits");
    }
}
