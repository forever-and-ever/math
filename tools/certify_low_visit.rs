//! Residue certificates for audits/low-visit.md and audits/echo-switch.md.
//! Compile with overflow checks. Only the dyadic registers wrap.

use std::mem::swap;

fn inverse(odd: u64) -> u64 {
    assert_eq!(odd % 2, 1);
    let mut x = odd;
    for _ in 0..5 {
        x = x.wrapping_mul(2_u64.wrapping_sub(x.wrapping_mul(odd)));
    }
    assert_eq!(odd.wrapping_mul(x), 1);
    x
}

/// X(z) = 4u z + 1, Y(z) = (z-1)/(2v).
struct Letters {
    u: u64,
    v: u64,
}

impl Letters {
    fn new(n: u64, b: i64) -> Self {
        let b = b.cast_unsigned();
        Self {
            u: n.wrapping_mul(inverse(b.wrapping_mul(b))),
            v: n.wrapping_mul(inverse(b)),
        }
    }
}

/// Peel a word from the left. Store 64 times the current point.
/// At most 19 divisions by four leave at least 26 correct bits.
fn covers(letters: &Letters, limit: u32, point: u64) -> bool {
    fn peel(undo_x: u64, push_y: u64, limit: u32, z: u64, x: u32, y: u32) -> bool {
        if x > y && z.is_multiple_of(64) {
            return true;
        }
        let next = z.wrapping_sub(64);
        if x <= y
            && next.is_multiple_of(4)
            && peel(
                undo_x,
                push_y,
                limit,
                (next / 4).wrapping_mul(undo_x),
                x + 1,
                y,
            )
        {
            return true;
        }
        y < limit
            && y <= 2 * x
            && peel(
                undo_x,
                push_y,
                limit,
                z.wrapping_mul(push_y).wrapping_add(64),
                x,
                y + 1,
            )
    }
    peel(
        inverse(letters.u),
        2_u64.wrapping_mul(letters.v),
        limit,
        64 * point,
        0,
        0,
    )
}

fn uniform(b: i64) {
    // At precision one all odd n mod 4 and both point residues.
    let mut holes = vec![(1, 0), (1, 1), (3, 0), (3, 1)];
    print!("b={b} misses");
    for bits in 2..=20 {
        let mut next = Vec::new();
        for (n, z) in holes {
            for lift in [n, n + (1 << bits)] {
                let letters = Letters::new(lift, b);
                for point in [z, z + (1 << (bits - 1))] {
                    if !covers(&letters, bits - 2, point) {
                        next.push((lift, point));
                    }
                }
            }
        }
        print!(" {}", next.len());
        holes = next;
    }
    println!();
    assert_eq!(holes.len(), 0, "uncovered inputs for b={b}");
}

/// All orderings of 14 X and 12 Y. Track 2^12 times the slope
/// and offset of the prefix, losing at most twelve high bits.
fn small(letters: &Letters) {
    fn append(hits: &mut [bool], factors: (u64, u64), x: u32, y: u32, slope: u64, offset: u64) {
        if x > 0 {
            append(
                hits,
                factors,
                x - 1,
                y,
                slope.wrapping_mul(factors.0) << 2,
                offset.wrapping_add(slope),
            );
        }
        if y > 0 {
            assert_eq!(slope % 2, 0);
            let next = (slope / 2).wrapping_mul(factors.1);
            append(hits, factors, x, y - 1, next, offset.wrapping_sub(next));
        }
        if x == 0 && y == 0 && offset.is_multiple_of(4096) {
            hits[usize::from(u16::try_from((offset >> 12) & 65535).unwrap())] = true;
        }
    }
    let mut hits = vec![false; 65536];
    let factors = (letters.u, inverse(letters.v));
    append(&mut hits, factors, 14, 12, 4096, 0);
    assert!(hits.into_iter().all(|hit| hit));
}

/// For the three lifts of a phase, successor phase indices for a
/// rise by one. Other increments walk forward on the same cycle.
struct Gate {
    phase: usize,
    targets: [u32; 3],
}

struct Cycle {
    gates: Vec<Gate>,
    period: usize,
}

impl Cycle {
    fn new(n: i32, a: i32, precision: u32) -> Vec<Self> {
        let modulus = 3_i32.pow(precision);
        let high = 3 * modulus;
        let mut seeds = vec![0];
        let period = match n {
            4 | -8 | 16 => modulus,
            -4 | -16 => modulus / 3 * 2,
            8 => {
                // The admissible residues modulo nine form two pairs:
                // {0, 1} and {r, 1-r}, with r = 3/a.
                seeds.push((3 * a.signum() * ((modulus + 1) / 2)).rem_euclid(high));
                modulus / 9 * 2
            }
            _ => unreachable!(),
        };
        let advance = |x: i32| (n * x + 1_i32).rem_euclid(high);
        let index = |x: i32| usize::try_from(x.rem_euclid(modulus)).unwrap();
        let mut position: Vec<Option<u32>> = vec![None; usize::try_from(modulus).unwrap()];
        let mut cursor = 0;
        for &seed in &seeds {
            let mut x = seed;
            for _ in 0..period {
                x = advance(x);
                assert!(position[index(x)].replace(cursor).is_none());
                cursor += 1;
            }
            assert_eq!(x.rem_euclid(modulus), seed.rem_euclid(modulus));
        }
        let mut cycles = Vec::new();
        // At a gate x is divisible by three. F^period translates
        // all such x by the same jump at the extra trit.
        let jump = (0..period).fold(0, |x, _| advance(x));
        assert!(jump == modulus || jump == 2 * modulus);
        for seed in seeds {
            let mut gates = Vec::new();
            let mut x = seed;
            for phase in 0..period {
                if x % 3 == 0 {
                    let targets = [0, 1, 2].map(|t| position[index(a * (x / 3 + t * (jump / 3)))]);
                    if targets[0].is_some() {
                        gates.push(Gate {
                            phase: usize::try_from(phase).unwrap(),
                            targets: targets.map(Option::unwrap),
                        });
                    }
                }
                x = advance(x);
            }
            assert_eq!(gates[0].phase, 0);
            cycles.push(Self {
                gates,
                period: usize::try_from(period).unwrap(),
            });
        }
        cycles
    }

    fn read(&self, debt: &[i32], after: &mut [i32]) {
        let costs = |gate: &Gate| gate.targets.map(|i| debt[i as usize] - 1);
        // A single wrap to the first gate already suffices.
        let mut best = costs(&self.gates[0]);
        best.rotate_left(1);
        let mut end = self.period;
        for gate in self.gates.iter().rev() {
            for slot in after[gate.phase + 1..end].iter_mut().rev() {
                best = best.map(|d| d + 1);
                *slot = *best.iter().max().unwrap();
            }
            let now = costs(gate);
            best = [0, 1, 2].map(|i| now[i].min(best[i] + 1));
            after[gate.phase] = *best.iter().max().unwrap();
            end = gate.phase;
        }
    }

    fn verify(n: i32, a: i32, precision: u32, burn: usize, steps: usize, bound: i32) {
        let cycles = Self::new(n, a, precision);
        let period = cycles[0].period;
        let mut debt = vec![0; period * cycles.len()];
        let mut after = debt.clone();
        let mut advance = |debt: &mut Vec<i32>| {
            for (cycle, target) in cycles.iter().zip(after.chunks_exact_mut(period)) {
                cycle.read(debt, target);
            }
            swap(debt, &mut after);
        };
        for _ in 0..burn {
            advance(&mut debt);
        }
        let before = debt.clone();
        for _ in 0..steps {
            advance(&mut debt);
        }
        let loss = debt.iter().zip(before).map(|(x, y)| x - y).max().unwrap();
        println!("n={n} a={a} precision={precision} burn={burn} steps={steps} loss={loss}");
        assert!(loss <= bound);
    }
}

fn main() {
    for b in [3, -3] {
        uniform(b);
        for j in 3..=8 {
            let n = 3_i64.pow(j);
            for signed in [n, -n] {
                small(&Letters::new(signed.cast_unsigned(), b));
            }
        }
        println!("b={b} all 16-bit residues at both signs for exponents 3 through 8");
    }
    for (n, a, precision) in [(4, 2, 11), (4, -2, 11), (-4, -2, 13), (-4, 2, 15)] {
        Cycle::verify(n, a, precision, 0, 192, 56);
    }
    for (n, a, precision, steps, bound) in [
        (16, 2, 14, 21, 3),
        (16, -2, 14, 14, 2),
        (-16, 2, 15, 69, 10),
        (-16, -2, 15, 55, 8),
        (-8, 2, 14, 21, 4),
        (-8, -2, 14, 16, 3),
        (8, 2, 16, 31, 6),
        (8, -2, 16, 118, 23),
    ] {
        Cycle::verify(n, a, precision, 28, steps, bound);
    }
}
