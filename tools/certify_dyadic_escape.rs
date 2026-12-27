//! Two covers for the odd columns of x ↦ x+2, x ↦ N/(x+1).
//! Astra 6.3, elicited by @eternalism_4eva. See audits/dyadic-escape.md.
//! Run with overflow checks. Only modular inversion uses wrapping arithmetic.

use std::num::Wrapping;

type Row = (u64, u64);

fn modulus<const N: u64>(depth: u32) -> u64 {
    2 * N.pow(depth)
}

// A digit is admissible on the whole cylinder a/b ≡ z mod m.
// The child is b/((a+j b)/N) mod m/N.
fn turns<const N: u64>(z: u64, m: u64) -> impl Iterator<Item = (u64, u64)> {
    assert!(z < m && z % 2 == 1 && m >= 2 * N);
    let first = (3 * N - z % (2 * N)) % (2 * N);
    (first..28 * N)
        .step_by(usize::try_from(2 * N).unwrap())
        .map(move |j| {
            assert_eq!((z + j) % (2 * N), N);
            let w = Wrapping((z + j) / N);
            let mut v = w;
            for _ in 0..5 {
                v *= Wrapping(2) - w * v;
            }
            assert_eq!((v * w).0, 1);
            (j, v.0 % (m / N))
        })
}

// A row (p,q) at depth d prices some word of at most d digits:
// the final a+Nb is (p a+q b)/N^d. Discarding a row only loses witnesses.
struct Prices<const N: u64, const TABLE: u32>(Vec<Vec<Row>>);

impl<const N: u64, const TABLE: u32> Prices<N, TABLE> {
    fn at(&self, z: u64) -> &[Row] {
        &self.0[usize::try_from(z / 2).unwrap()]
    }

    fn build() -> Self {
        let mut tree = Self(vec![vec![(1, N)]]);
        for depth in 1..=TABLE {
            let m = modulus::<N>(depth);
            let mut next = Vec::new();
            let mut candidates = Vec::new();
            for z in (1..m).step_by(2) {
                candidates.push((m / 2, N * (m / 2)));
                for (j, child) in turns::<N>(z, m) {
                    for &(p, q) in tree.at(child) {
                        candidates.push((q, N * p + j * q));
                    }
                }
                candidates.sort_unstable();
                let mut least = u64::MAX;
                next.push(
                    candidates
                        .drain(..)
                        .filter(|&(_, q)| {
                            let keep = q < least;
                            least = least.min(q);
                            keep
                        })
                        .collect(),
                );
            }
            tree = Self(next);
        }
        tree
    }

    // a,b are real test coordinates independent of the cylinder z.
    fn beats(&self, depth: u32, z: u64, a: u128, b: u128, bound: u128) -> bool {
        let n = u128::from(N);
        if depth == TABLE {
            return self
                .at(z)
                .iter()
                .any(|&(p, q)| u128::from(p) * a + u128::from(q) * b < bound * n.pow(TABLE));
        }
        if a + n * b < bound {
            return true;
        }
        // Even the all-ones continuation is too expensive. A shorter
        // continuation can be padded by ones without increasing its price.
        let (mut p, mut q) = (1, n);
        for _ in 0..depth {
            (p, q) = (q, n * p + q);
        }
        if p * a + q * b >= bound * n.pow(depth) {
            return false;
        }
        turns::<N>(z, modulus::<N>(depth))
            .any(|(j, child)| self.beats(depth - 1, child, n * b, a + u128::from(j) * b, n * bound))
    }
}

fn refine<const N: u64>(depth: u32, limit: u32, z: u64, covered: &impl Fn(u32, u64) -> bool) {
    if covered(depth, z) {
        return;
    }
    assert!(depth < limit, "uncovered z={z} at depth {depth}");
    for k in 0..N {
        refine::<N>(depth + 1, limit, z + k * modulus::<N>(depth), covered);
    }
}

fn check<const N: u64, const TABLE: u32>(r: u32, outer: u32, annulus: u32) {
    assert!(N.is_power_of_two() && N >= 8);
    let prices = Prices::<N, TABLE>::build();
    for z in (1..modulus::<N>(TABLE)).step_by(2) {
        if z % (2 * N) != 1 {
            refine::<N>(TABLE, outer, z, &|depth, t| {
                (depth > r
                    && (1..3 * N)
                        .step_by(2)
                        .any(|i| (t + i) % modulus::<N>(r + 1) == 0))
                    || prices.beats(depth, t, 0, 1, N.into())
            });
        }
    }
    assert!(r + 1 >= TABLE);
    for k in 1..N {
        refine::<N>(r + 1, annulus, 1 + k * modulus::<N>(r), &|depth, t| {
            prices.beats(depth, t, 4, 4, N.into())
        });
    }
    println!("N={N}: outer cover and escape annulus verified.");
}

fn main() {
    check::<8, 7>(6, 13, 15);
    check::<16, 5>(4, 9, 10);
    check::<32, 4>(3, 7, 9);
    check::<64, 3>(3, 7, 8);
}
