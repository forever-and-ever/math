//! The 3-adic branches need longer words. Keep the exact prefix matrix
//! and the image of the chosen integral representative together.
//! See audits/third-reciprocal.md.

use super::{gcd, Atlas, Gap, Price, Ray};
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
struct Row {
    a: i128,
    b: i128,
    value: i128,
}

impl Row {
    fn plus(self, rhs: Self) -> Self {
        Self {
            a: self.a + rhs.a,
            b: self.b + rhs.b,
            value: self.value + rhs.value,
        }
    }

    fn refine(&mut self, digit: i128) {
        self.value += digit * self.a;
    }
}

// With k divisions the prefix acts by the two rows divided by 3^k.
// The value fields already include that division. A new digit adds
// digit * 3^k to the first entry of the representative.
#[derive(Clone, Copy)]
struct Prefix(Row, Row);

impl Prefix {
    fn start(a: i128, b: i128) -> Self {
        Self(
            Row {
                a: 1,
                b: 0,
                value: a,
            },
            Row {
                a: 0,
                b: 1,
                value: b,
            },
        )
    }

    fn extend(self, fuel: u32, append: &mut impl FnMut(Self)) {
        let Self(top, bottom) = self;
        if top.value % 3 == 0 {
            append(Self(
                Row {
                    a: 3 * bottom.a,
                    b: 3 * bottom.b,
                    ..bottom
                },
                Row {
                    value: top.value / 3,
                    ..top
                },
            ));
        } else if fuel > 0 {
            self.upper().extend(fuel - 1, append);
            self.lower().extend(fuel - 1, append);
        }
    }

    fn upper(self) -> Self {
        Self(self.0.plus(self.1), self.1)
    }

    fn lower(self) -> Self {
        Self(self.0, self.1.plus(self.0))
    }

    fn priority(self) -> i128 {
        let Self(u, v) = self;
        let left = u.a + 2 * v.a;
        let right = u.b + 2 * v.b;
        (5 * left + 2 * right).min(2 * left + 3 * right)
    }
}

#[derive(Clone, Copy)]
struct Budget {
    width: usize,
    fuel: u32,
}

impl Budget {
    fn advance(self, paths: &[Prefix], digit: i128, rank: fn(Prefix) -> i128) -> Vec<Prefix> {
        let mut ranked = Vec::with_capacity(paths.len() * 6);
        for &Prefix(mut u, mut v) in paths {
            u.refine(digit);
            v.refine(digit);
            Prefix(u, v).extend(self.fuel, &mut |word| {
                ranked.push(((rank(word), ranked.len()), word))
            });
        }
        // Any subset is sound. Ordering affects search cost only.
        if ranked.len() > self.width {
            ranked.select_nth_unstable_by_key(self.width, |row| row.0);
            ranked.truncate(self.width);
        }
        ranked.sort_unstable_by_key(|row| row.0);
        ranked.into_iter().map(|(_, word)| word).collect()
    }
}

#[derive(Clone, Copy)]
struct Anchor {
    a: i128,
    b: i128,
    depth: u32,
    cents: i128,
    loop_word: &'static str,
    period: u32,
}

const ONE: Anchor = Anchor {
    a: 1,
    b: 1,
    depth: 13,
    cents: 189,
    loop_word: "UUI",
    period: 1,
};
const FIVE: Anchor = Anchor {
    a: 5,
    b: 4,
    depth: 18,
    cents: 980,
    loop_word: "UUUUUUUIUIUUIUIUUIUUUUIUUIUIUI",
    period: 9,
};

impl Anchor {
    fn check_return(self) {
        let Prefix(mut u, mut v) = Prefix::start(self.a, self.b);
        let mut divisions = 0;
        for c in self.loop_word.bytes() {
            match c {
                b'U' => u = u.plus(v),
                b'I' => {
                    (u, v) = (v.plus(v).plus(v), u);
                    divisions += 1;
                }
                _ => unreachable!(),
            }
        }
        assert_eq!(divisions, self.period);
        let factor = 3_i128.pow(divisions);
        assert_eq!((u.value, v.value), (self.a * factor, self.b * factor));
        assert_eq!((u.a * v.b - v.a * u.b).abs(), factor);
    }

    fn certify(self, atlas: &Atlas, bases: &BTreeSet<Ray>) {
        let m = atlas.level.three.modulus;
        self.check_return();
        assert!(bases.contains(&Ray(self.a as usize, self.b as usize)));
        let mut paths = vec![Prefix::start(self.a, self.b)];
        for k in 1..self.depth + self.period {
            paths = Budget {
                width: 20000,
                fuel: 6,
            }
            .advance(&paths, 0, |w| w.0.value + 2 * w.1.value);
            if k < self.depth {
                continue;
            }
            // The representative is (a + t 3^k, b), t any 3-adic unit.
            let offers: Vec<_> = paths
                .iter()
                .map(|&Prefix(x, y)| {
                    assert!(x.value > 0 && y.value > 0);
                    (
                        usize::try_from(x.a % m as i128).unwrap(),
                        usize::try_from(y.a % m as i128).unwrap(),
                        usize::try_from(x.value).unwrap(),
                        usize::try_from(y.value).unwrap(),
                    )
                })
                .collect();
            let mut total = 0_usize;
            for t in (1..m).filter(|z| z % 3 != 0) {
                let witness = offers.iter().position(|&(a, c, p, q)| {
                    let point = Ray(p + t * a, q + t * c);
                    atlas.prices(point).iter().any(|&Price(u, v)| {
                        100 * (u * p + v * q) < self.cents as usize * atlas.height.0
                    })
                });
                total += witness.unwrap_or_else(|| panic!("anchor {}, k={k}, t={t}", self.a)) + 1;
            }
            println!("anchor {} at {k}: {total} offers tried", self.a);
        }
    }

    fn price(self, Prefix(mut x, mut y): Prefix, power: i128) -> Option<Price> {
        let (mut a, mut b) = (x.value, y.value);
        if a < 0 && b < 0 {
            a = -a;
            b = -b;
        }
        if a <= 0 || b <= 0 {
            return None;
        }
        while a < self.a && b <= self.b {
            if b == self.b {
                x = x.plus(y);
                a += b;
            } else {
                y = x.plus(y);
                b += a;
            }
        }
        if (a, b) != (self.a, self.b) {
            return None;
        }
        let bound = |p: i128, q: i128| {
            let cost = self.cents * (p * self.b).max(q * self.a);
            let scale = 100 * power * self.a * self.b;
            ((cost * GRID as i128 + scale - 1) / scale)
                .try_into()
                .unwrap()
        };
        Some(Price(bound(x.a, y.a), bound(x.b, y.b)))
    }
}

const GRID: usize = 1 << 32;
const HEIGHT: Price = Price(GRID, 3 * GRID);

// A whole ball can use this bridge if the indicated anchor bounds
// cover every positive real slope. No claim about other centers.
struct Ball {
    u: i128,
    v: i128,
    modulus: i128,
}

impl Ball {
    fn find(u: i128, v: i128, anchor: Anchor, limit: u32) -> Option<Self> {
        let mut gap = Gap::open();
        let mut paths = vec![Prefix::start(u, v)];
        let mut power = 1;
        for k in 1..=limit {
            paths = Budget {
                width: 2500,
                fuel: 6,
            }
            .advance(&paths, 0, Prefix::priority);
            power *= 3;
            for &path in &paths {
                if let Some(cost) = anchor.price(path, power) {
                    gap.record(cost, HEIGHT);
                    if gap.covered() {
                        return Some(Self {
                            u,
                            v,
                            modulus: 3_i128.pow(anchor.depth + k),
                        });
                    }
                }
            }
        }
        None
    }

    fn contains(&self, z: i128) -> bool {
        (self.v * z - self.u) % self.modulus == 0
    }
}

fn bridges() -> Vec<Ball> {
    let mut result = Vec::new();
    for v in 1..=7 {
        if v % 3 == 0 {
            continue;
        }
        for u in -18_i128..=14 {
            if gcd(u.unsigned_abs() as usize, v as usize) != 1 {
                continue;
            }
            let ball = if u <= 0 {
                Ball::find(u, v, ONE, 6)
            } else if (10..=17).contains(&(u + 3 * v)) {
                Ball::find(u, v, FIVE, 12)
            } else {
                None
            };
            if let Some(b) = ball {
                result.push(b);
            }
        }
    }
    result
}

const M: usize = 3_usize.pow(10);
const BINS: usize = 30;
const UNIT: usize = M / 3;
const SCALE: usize = 1 << 26;
const LIMIT: Price = Price(SCALE * UNIT, 3 * SCALE * UNIT);

// One actual price per direction is enough for long prefixes.
// The direction is just a heuristic; test the full price row.
#[derive(Clone, Copy)]
struct Choice(u32, u32);

struct Suffix {
    atlas: Atlas,
    inverse: Vec<usize>,
    prices: Vec<Vec<Choice>>,
}

impl Suffix {
    fn build() -> Self {
        let atlas = Atlas::build(3, 10);
        assert_eq!(atlas.level.three.modulus, M);
        let inverse = (0..M)
            .map(|z| {
                if z % 3 == 0 {
                    0
                } else {
                    atlas.level.three.divide(1, z)
                }
            })
            .collect();
        let compress = |x: usize| {
            let denom = atlas.height.0 / UNIT;
            assert_eq!(denom * UNIT, atlas.height.0);
            x.div_ceil(denom).try_into().unwrap()
        };
        let prices = (0..=BINS)
            .map(|i| {
                atlas
                    .table
                    .iter()
                    .map(|cell| {
                        let &Price(u, v) = cell
                            .iter()
                            .min_by_key(|p| i * p.0 + (BINS - i) * p.1)
                            .unwrap();
                        Choice(compress(u), compress(v))
                    })
                    .collect()
            })
            .collect();
        Self {
            atlas,
            inverse,
            prices,
        }
    }

    fn index(&self, a: usize, b: usize) -> usize {
        let a = a % M;
        let b = b % M;
        if b % 3 != 0 {
            a * self.inverse[b] % M
        } else {
            assert_ne!(a % 3, 0);
            M + (b * self.inverse[a] % M) / 3
        }
    }

    fn offer(&self, word: Prefix, power: i128) -> Offer<'_> {
        let Prefix(u, v) = word;
        let sum = u.a + u.b + v.a + v.b;
        let bin = usize::try_from(((u.a + u.b) * BINS as i128 + sum / 2) / sum).unwrap();
        let ceiling = |p: i128| usize::try_from((p * SCALE as i128 + power - 1) / power).unwrap();
        let residue = |x: i128| usize::try_from(x % M as i128).unwrap();
        Offer {
            a: ceiling(u.a),
            b: ceiling(u.b),
            c: ceiling(v.a),
            d: ceiling(v.b),
            offset: Ray(residue(u.value), residue(v.value)),
            delta: Ray(residue(u.a), residue(v.a)),
            choices: &self.prices[bin],
        }
    }
}

struct Offer<'a> {
    a: usize,
    b: usize,
    c: usize,
    d: usize,
    offset: Ray,
    delta: Ray,
    choices: &'a [Choice],
}

impl Offer<'_> {
    fn narrow(&self, ctx: &Suffix, tail: usize, gap: &mut Gap) {
        let index = ctx.index(
            self.offset.0 + tail * self.delta.0,
            self.offset.1 + tail * self.delta.1,
        );
        let Choice(u, v) = self.choices[index];
        let price = Price(
            self.a * u as usize + self.c * v as usize,
            self.b * u as usize + self.d * v as usize,
        );
        gap.record(price, LIMIT);
    }
}

#[derive(Clone, Copy)]
struct Case {
    tail: usize,
    gap: Gap,
}

struct Search<'a> {
    ctx: &'a Suffix,
    bases: &'a BTreeSet<Ray>,
    balls: Vec<&'a Ball>,
    budget: Budget,
    max_depth: u32,
    steps: u64,
    reached: u32,
}

impl Search<'_> {
    fn cover(&mut self, low: i128, power: i128, paths: &[Prefix], input: &[Case]) -> bool {
        let Some(first) = input.first() else {
            return true;
        };
        let digit = first.tail % 3;
        let next = self.budget.advance(paths, digit as i128, Prefix::priority);
        let low = low + power * digit as i128;
        let power = 3 * power;
        let modulus = power * M as i128;
        let depth = power.ilog(3);
        self.reached = self.reached.max(depth);
        let offers: Vec<_> = next
            .iter()
            .map(|&word| self.ctx.offer(word, power))
            .collect();
        let mut kids: [Vec<Case>; 3] = std::array::from_fn(|_| Vec::new());
        for &case in input {
            assert_eq!(case.tail % 3, digit);
            for h in 0..3 {
                let tail = case.tail / 3 + h * (M / 3);
                let mut gap = case.gap;
                if offers.iter().any(|offer| {
                    offer.narrow(self.ctx, tail, &mut gap);
                    gap.covered()
                }) {
                    continue;
                }
                let z = low + power * tail as i128;
                if gap.done(z, modulus, self.bases) {
                    continue;
                }
                if self
                    .balls
                    .iter()
                    .any(|b| modulus >= b.modulus && b.contains(z))
                {
                    continue;
                }
                if depth >= self.max_depth {
                    return false;
                }
                kids[tail % 3].push(Case { tail, gap });
            }
        }
        self.steps += input.len() as u64;
        if self.steps > 1_500_000 {
            return false;
        }
        kids.iter()
            .all(|group| self.cover(low, power, &next, group))
    }
}

fn check(z: usize, ctx: &Suffix, bases: &BTreeSet<Ray>, balls: &[Ball]) -> (u32, usize) {
    if z % 9 == 1 {
        return (0, 0);
    }
    let mut gap = Gap::open();
    for &price in ctx.atlas.prices(Ray(z, 1)) {
        gap.record(price, ctx.atlas.height);
    }
    if gap.done(z as i128, M as i128, bases) {
        return (0, 0);
    }
    for (i, (width, fuel, depth)) in [(240, 5, 29), (500, 6, 36)].into_iter().enumerate() {
        let mut search = Search {
            ctx,
            bases,
            balls: balls
                .iter()
                .filter(|b| (b.v * z as i128 - b.u) % M as i128 == 0)
                .collect(),
            budget: Budget { width, fuel },
            max_depth: depth,
            steps: 0,
            reached: 0,
        };
        if search.cover(0, 1, &[Prefix::start(0, 1)], &[Case { tail: z, gap }]) {
            return (search.reached, i + 1);
        }
    }
    panic!("uncovered class {z} modulo {M}")
}

pub(super) fn verify(bases: &BTreeSet<Ray>) {
    let atlas = Atlas::build(3, 13);
    ONE.certify(&atlas, bases);
    FIVE.certify(&atlas, bases);
    drop(atlas);
    let balls = bridges();
    let ctx = Suffix::build();
    let workers = std::thread::available_parallelism().unwrap().get();
    let mut counts = [0_usize; 3];
    let mut depth = 0;
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for rank in 0..workers {
            let ctx = &ctx;
            let balls = &balls;
            handles.push(scope.spawn(move || {
                let mut counts = [0_usize; 3];
                let mut depth = 0;
                for z in (rank..M).step_by(workers) {
                    let (d, i) = check(z, ctx, bases, balls);
                    counts[i] += 1;
                    depth = depth.max(d);
                }
                (depth, counts)
            }));
        }
        for handle in handles {
            let (d, c) = handle.join().unwrap();
            depth = depth.max(d);
            for (n, g) in counts.iter_mut().zip(c) {
                *n += g;
            }
        }
    });
    println!("3/x: depth {depth}, classes {counts:?}");
    assert_eq!(counts.iter().sum::<usize>(), M);
}
