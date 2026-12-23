//! Finite cover in audits/collatz-cover.md. Run with integer overflow checks.
//! The two axes are (N/2^P mod 81) and (N/3^Q mod 32), each with a real interval.

use std::ops::Range;

const FLOOR: usize = 20_000;
const START: usize = 1 << 21;
const STEP: usize = 16;
const ORIGIN: usize = 5 * STEP;
const CELLS: usize = 11 * STEP;
const H: usize = 81;
const K: usize = 32;

// Integer grid mantissas. The same spacing repeats at each power of the base.
const TWO: [u128; STEP] = [
    100_000_000_000,
    104_427_378_242,
    109_050_773_266,
    113_878_863_475,
    118_920_711_500,
    124_185_781_207,
    129_683_955_465,
    135_425_554_693,
    141_421_356_237,
    147_682_614_593,
    154_221_082_540,
    161_049_033_194,
    168_179_283_050,
    175_625_216_037,
    183_400_808_640,
    191_520_656_139,
];
const THREE: [u128; STEP] = [
    100_000_000_000,
    107_107_548_307,
    114_720_269_043,
    122_874_067_584,
    131_607_401_295,
    140_961_460_918,
    150_980_364_847,
    161_711_367_213,
    173_205_080_756,
    185_515_715_542,
    198_701_334_642,
    212_824_127_989,
    227_950_705_695,
    244_152_412_219,
    261_505_662_861,
    280_092_304_175,
];

struct Axis {
    base: usize,
    modulus: usize,
    grid: [u128; CELLS + 1],
}

impl Axis {
    fn new(base: usize, modulus: usize, mantissas: &[u128; STEP]) -> Self {
        let grid = std::array::from_fn(|i| {
            mantissas[i % STEP] * (base as u128).pow(u32::try_from(i / STEP).unwrap())
        });
        assert!(grid[0] > 0 && grid.windows(2).all(|w| w[0] < w[1]));
        Self {
            base,
            modulus,
            grid,
        }
    }

    fn unit(&self) -> u128 {
        self.grid[ORIGIN]
    }

    // Both the input interval and the returned range of cells are half open.
    // The endpoints are in grid units, rounded outwards to integers.
    fn cover(&self, floor_lo: u128, ceil_hi: u128) -> Option<Range<usize>> {
        let first = self
            .grid
            .partition_point(|&z| z <= floor_lo)
            .checked_sub(1)?;
        let end = self.grid.partition_point(|&z| z < ceil_hi);
        if end > CELLS {
            return None;
        }
        assert!(first < end);
        Some(first..end)
    }

    // All exponents for which N/base^exponent is on the grid.
    fn locations(&self, n: usize) -> Vec<(usize, usize, usize)> {
        let top = n as u128 * self.unit();
        let mut power = 1;
        let mut list = Vec::new();
        let mut residue = n % self.modulus;
        let inverse = (1..self.modulus)
            .find(|m| m * self.base % self.modulus == 1)
            .unwrap();
        assert_eq!(inverse * self.base % self.modulus, 1);
        for e in 0.. {
            if top < self.grid[0] * power {
                return list;
            }
            if top < self.grid[CELLS] * power {
                let i = self.grid.partition_point(|&z| z * power <= top) - 1;
                assert_eq!(
                    residue * usize::try_from(power % self.modulus as u128).unwrap() % self.modulus,
                    n % self.modulus
                );
                list.push((e, i, residue));
            }
            power *= self.base as u128;
            residue = residue * inverse % self.modulus;
        }
        unreachable!()
    }

    // Fix the real cell i and try a first row (or column) at offset d.
    // With A = base^d * X, the two images are (A−1)/other and Y*(A−1)/A.
    fn cuts(&self, other: &Self, i: usize) -> Vec<Cut> {
        let mut cuts = Vec::new();
        let unit = self.unit();
        let b = other.base as u128;
        let mut scale = 1usize;
        while self.grid[i] * (scale as u128) <= unit + b * self.grid[CELLS] {
            let lo = self.grid[i] * scale as u128;
            let hi = self.grid[i + 1] * scale as u128;
            let step = scale;
            scale *= self.base;
            // At N >= START the residual N' must be >= FLOOR. The subtracted
            // power N/A must be at least the opposite modulus (a power of this base).
            if lo <= unit
                || (lo - unit) * (START as u128) < b * lo * FLOOR as u128
                || hi * other.modulus as u128 > unit * START as u128
            {
                continue;
            }
            let Some(active) = self.cover((lo - unit) / b, (hi - unit).div_ceil(b)) else {
                continue;
            };
            let passive = other
                .grid
                .windows(2)
                .map(|w| other.cover(w[0] * (lo - unit) / lo, (w[1] * (hi - unit)).div_ceil(hi)))
                .collect();
            let residue = (0..self.modulus * other.base)
                .map(|u| {
                    let m = u * step;
                    if m % other.base != 1 {
                        return None;
                    }
                    let v = (m - 1) / other.base % self.modulus;
                    (!v.is_multiple_of(other.base)).then_some(v)
                })
                .collect();
            cuts.push(Cut {
                active,
                passive,
                residue,
            });
        }
        cuts
    }
}

struct Cut {
    active: Range<usize>,
    passive: Vec<Option<Range<usize>>>,
    residue: Vec<Option<usize>>,
}

struct Rules {
    cuts: Vec<Vec<Cut>>,
    base: usize,
    modulus: usize,
    lifts: usize,
}

impl Rules {
    fn new(axis: &Axis, other: &Axis) -> Self {
        Self {
            cuts: (0..CELLS).map(|i| axis.cuts(other, i)).collect(),
            base: axis.base,
            modulus: axis.modulus,
            lifts: other.base,
        }
    }

    fn supports(
        &self,
        i: usize,
        j: usize,
        u: usize,
        live: impl Fn(usize, usize, usize) -> bool,
    ) -> bool {
        // Tighten the bound by one, without changing N.
        if i + STEP < CELLS && live(i + STEP, j, u * self.base % self.modulus) {
            return true;
        }
        // Every lift of the current residue must have a valid choice.
        (0..self.lifts).all(|t| {
            self.cuts[i].iter().any(|cut| {
                let Some(next) = cut.residue[u + t * self.modulus] else {
                    return false;
                };
                let Some(span) = &cut.passive[j] else {
                    return false;
                };
                cut.active
                    .clone()
                    .all(|p| span.clone().all(|q| live(p, q, next)))
            })
        })
    }
}

type Sheet = [[bool; K]; H];

// Minimal P at height bound Q, indexed by N+1 so the empty diagram has index zero.
// A first column of height Q gives N=3^Q+2N'. P=1 means width zero.
fn widths() -> Vec<Vec<u8>> {
    let mut widths = Vec::new();
    let mut best = vec![u8::MAX; START + 1];
    best[0] = 1;
    let mut power = 1;
    while power <= START + 2 {
        if power > 1 {
            for n in (power - 2..START).step_by(2) {
                let prev = best[(n + 2 - power) / 2];
                if prev != u8::MAX {
                    best[n + 1] = best[n + 1].min(prev + 1);
                }
            }
        }
        widths.push(best.clone());
        power *= 3;
    }
    widths
}

fn base(x: &Axis, y: &Axis) -> Vec<Sheet> {
    let minimum = widths();
    let mut live = vec![[[true; K]; H]; CELLS * CELLS];
    for n in (FLOOR + 1..START)
        .step_by(2)
        .filter(|n| !n.is_multiple_of(3))
    {
        let xs = x.locations(n);
        for (q, j, v) in y.locations(n) {
            let need = minimum[q.min(minimum.len() - 1)][n + 1];
            for &(p, i, u) in &xs {
                if p < usize::from(need) {
                    live[i * CELLS + j][u][v] = false;
                }
            }
        }
    }
    live
}

fn main() {
    let x = Axis::new(2, H, &TWO);
    let y = Axis::new(3, K, &THREE);
    let rows = Rules::new(&x, &y);
    let columns = Rules::new(&y, &x);
    let mut live = base(&x, &y);
    let size = loop {
        let mut dropped = false;
        let mut count = 0;
        for i in (0..CELLS).rev() {
            for j in (0..CELLS).rev() {
                for u in (1..H).filter(|u| !u.is_multiple_of(3)) {
                    for v in (1..K).step_by(2) {
                        if !live[i * CELLS + j][u][v] {
                            continue;
                        }
                        if rows.supports(i, j, u, |a, b, r| live[a * CELLS + b][r][v])
                            || columns.supports(j, i, v, |b, a, r| live[a * CELLS + b][u][r])
                        {
                            count += 1;
                        } else {
                            live[i * CELLS + j][u][v] = false;
                            dropped = true;
                        }
                    }
                }
            }
        }
        if !dropped {
            break count;
        }
    };
    assert_eq!(size, 14_394_492);
    // All units V work at U=1 for 11/10 < X,Y < 9/8.
    let (i, j) = (82, 81);
    for (axis, r) in [(&x, i), (&y, j)] {
        assert!(10 * axis.grid[r] <= 11 * axis.unit());
        assert!(8 * axis.grid[r + 1] >= 9 * axis.unit());
    }
    assert!((1..K).step_by(2).all(|v| live[i * CELLS + j][1][v]));
    println!("{size} boxes; 16/16 central residues");
}
