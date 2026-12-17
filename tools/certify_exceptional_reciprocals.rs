//! Descent for x ↦ x + 1 and x ↦ n/x at n = 3, 4 and 6.
//! See audits/exceptional-reciprocals.md. Compile with -C overflow-checks=yes.

use std::collections::{BTreeSet, VecDeque};

mod third_reciprocal;

fn gcd(mut a: usize, mut b: usize) -> usize {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Ray(usize, usize);

impl Ray {
    fn primitive(self) -> Self {
        let Self(a, b) = self;
        let g = gcd(a, b);
        Self(a / g, b / g)
    }

    fn apply(self, step: Move) -> Self {
        let Self(a, b) = self;
        match step {
            Upper => Self(a + b, b),
            Lower => Self(a, a + b),
            Invert(g, q) => {
                assert_eq!(a % g, 0);
                Self(q * b, a / g)
            }
        }
    }
}

struct Chart {
    prime: usize,
    modulus: usize,
}

impl Chart {
    fn size(&self) -> usize {
        self.modulus + self.modulus / self.prime
    }

    fn representative(&self, i: usize) -> Ray {
        if i < self.modulus {
            Ray(i, 1)
        } else {
            Ray(1, self.prime * (i - self.modulus))
        }
    }

    fn divide(&self, x: usize, y: usize) -> usize {
        let m = self.modulus;
        // At 2 and 3 a nonzero prime-field element is its own inverse.
        let mut inv = y % self.prime;
        let mut precision = self.prime;
        while precision < m {
            inv = inv * (m + 2 - y % m * inv % m) % m;
            precision *= precision;
        }
        assert_eq!(y % m * inv % m, 1);
        x % m * inv % m
    }

    fn index(&self, Ray(a, b): Ray) -> usize {
        if self.modulus == 1 {
            0
        } else if b % self.prime != 0 {
            self.divide(a, b)
        } else {
            self.modulus + self.divide(b, a) / self.prime
        }
    }
}

struct Level {
    two: Chart,
    three: Chart,
}

impl Level {
    fn new(n: usize, d: u32) -> Self {
        let two = 1_usize << n.trailing_zeros();
        Self {
            two: Chart {
                prime: 2,
                modulus: two.pow(d),
            },
            three: Chart {
                prime: 3,
                modulus: (n / two).pow(d),
            },
        }
    }

    fn size(&self) -> usize {
        self.two.size() * self.three.size()
    }

    fn representative(&self, index: usize) -> Ray {
        let Ray(a, b) = self.two.representative(index / self.three.size());
        if self.three.modulus == 1 {
            return Ray(a, b);
        }
        let Ray(c, d) = self.three.representative(index % self.three.size());
        let m = self.two.modulus;
        let join = |x: usize, y: usize| {
            x + m * self
                .three
                .divide(y + self.three.modulus - x % self.three.modulus, m)
        };
        Ray(join(a, c), join(b, d))
    }

    fn index(&self, r: Ray) -> usize {
        self.two.index(r) * self.three.size() + self.three.index(r)
    }
}

// Each row bounds the height after one particular word, in units of
// 1/(height.0). Its output has integral coordinates and unit denominator.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Price(usize, usize);

#[derive(Clone, Copy)]
enum Move {
    Upper,
    Lower,
    Invert(usize, usize),
}

use Move::{Invert, Lower, Upper};

impl Move {
    fn reciprocal(n: usize, r: Ray) -> Self {
        let g = gcd(n, r.0);
        Invert(g, n / g)
    }

    fn loses_level(self) -> bool {
        matches!(self, Invert(g, q) if q % g != 0)
    }

    fn charge(self, Price(u, v): Price) -> Price {
        match self {
            Upper => Price(u, u + v),
            Lower => Price(u + v, v),
            Invert(g, q) => Price(v.div_ceil(g), q * u),
        }
    }
}

type Ledger = Vec<Price>;

// Pruning may lose useful words but cannot introduce a spurious bound.
fn prune(offers: &mut Ledger) {
    offers.sort_unstable();
    let mut n = 0;
    for i in 0..offers.len() {
        let Price(c, f) = offers[i];
        if n > 0 && offers[n - 1].1 <= f {
            continue;
        }
        while n >= 2 {
            let Price(a, d) = offers[n - 2];
            let Price(b, e) = offers[n - 1];
            if (d - e) as u128 * (c - b) as u128 > (e - f) as u128 * (b - a) as u128 {
                break;
            }
            n -= 1;
        }
        offers[n] = Price(c, f);
        n += 1;
    }
    offers.truncate(n);
}

fn prepend(dest: &mut Ledger, step: Move, source: &[Price]) {
    dest.extend(source.iter().map(|&p| step.charge(p)));
}

struct Atlas {
    level: Level,
    table: Vec<Ledger>,
    height: Price,
}

impl Atlas {
    fn build(n: usize, depth: u32) -> Self {
        let unit = n.pow(depth + 4);
        let height = Price(unit, n * unit);
        let mut level = Level::new(n, 1);
        let mut table = vec![vec![]; level.size()];
        for z in 0..n {
            table[level.index(Ray(z, 1))].push(height)
        }
        for d in 2..=depth {
            let finer = Level::new(n, d);
            let mut next = vec![vec![]; finer.size()];
            let mut peers = Vec::with_capacity(next.len());
            for (i, cell) in next.iter_mut().enumerate() {
                let r = finer.representative(i);
                assert_eq!(finer.index(r), i);
                if gcd(n, r.1) == 1 {
                    cell.push(height);
                }
                let step = Move::reciprocal(n, r);
                let image = r.apply(step);
                let peer = if step.loses_level() {
                    prepend(cell, step, &table[level.index(image)]);
                    prune(cell);
                    None
                } else {
                    Some((step, finer.index(image)))
                };
                peers.push((
                    finer.index(r.apply(Upper)),
                    finer.index(r.apply(Lower)),
                    peer,
                ));
            }
            let mut pool = Ledger::new();
            for _ in 0..9 {
                for (i, &(u, l, peer)) in peers.iter().enumerate() {
                    pool.clone_from(&next[i]);
                    prepend(&mut pool, Upper, &next[u]);
                    prepend(&mut pool, Lower, &next[l]);
                    if let Some((step, j)) = peer {
                        prepend(&mut pool, step, &next[j]);
                    }
                    prune(&mut pool);
                    next[i].clone_from(&pool);
                }
            }
            level = finer;
            table = next;
        }
        Self {
            level,
            table,
            height,
        }
    }

    fn prices(&self, r: Ray) -> &[Price] {
        &self.table[self.level.index(r)]
    }
}

#[derive(Clone, Copy)]
struct Ratio(usize, usize);

impl Ratio {
    fn cross(self, other: Self) -> u128 {
        self.0 as u128 * other.1 as u128
    }

    fn less(self, other: Self) -> bool {
        self.cross(other) < other.cross(self)
    }
}

// Keep the closed interval on which all words so far cost at least the initial height.
#[derive(Clone, Copy)]
struct Gap {
    lo: Ratio,
    hi: Ratio,
}

impl Gap {
    fn open() -> Self {
        Self {
            lo: Ratio(0, 1),
            hi: Ratio(1, 0),
        }
    }

    fn record(&mut self, Price(u, v): Price, Price(scale, bound): Price) {
        if u < scale {
            let high = Ratio(v.saturating_sub(bound), scale - u);
            if high.less(self.hi) {
                self.hi = high;
            }
        } else if v < bound {
            let low = Ratio(bound - v, u - scale);
            if self.lo.less(low) {
                self.lo = low;
            }
        }
    }

    fn covered(&self) -> bool {
        self.hi.0 == 0 || self.lo.1 == 0 || self.hi.less(self.lo)
    }

    fn done(&self, z: i128, m: i128, bases: &BTreeSet<Ray>) -> bool {
        if self.covered() {
            return true;
        }
        if self.lo.less(self.hi) {
            return false;
        }
        let Ray(a, b) = Ray(self.lo.0, self.lo.1).primitive();
        bases.contains(&Ray(a, b))
            || z.checked_mul(b as i128)
                .is_some_and(|w| w % m != a as i128 % m)
    }
}

struct Probe<'a> {
    n: usize,
    atlas: &'a Atlas,
    path: Vec<Move>,
    gap: Gap,
}

impl Probe<'_> {
    fn visit(&mut self, r: Ray, fuel: usize, spare: usize) {
        let inverted = matches!(self.path.last(), Some(Invert(..)));
        if self.path.is_empty() || inverted {
            for &price in self.atlas.prices(r) {
                let cost = self
                    .path
                    .iter()
                    .rev()
                    .fold(price, |p, &step| step.charge(p));
                self.gap.record(cost, self.atlas.height);
            }
        }
        if fuel == 0 || spare == 0 || self.gap.covered() {
            return;
        }
        let reciprocal = Move::reciprocal(self.n, r);
        for step in [reciprocal, Upper, Lower] {
            if inverted && matches!(step, Invert(..)) {
                continue;
            }
            self.path.push(step);
            self.visit(
                r.apply(step),
                fuel - 1,
                spare - usize::from(step.loses_level()),
            );
            self.path.pop();
        }
    }
}

fn shallow(n: usize, atlas: &Atlas, cut: usize, bases: &BTreeSet<Ray>) {
    let mut m = atlas.level.two.modulus * atlas.level.three.modulus;
    assert_eq!(m % cut, 0);
    let mut pending: Vec<_> = (0..m)
        .filter(|&z| {
            let u = z + (n - z % n) % n;
            u % cut != 0 && !(z % n == 1 && gcd(u / n, n) == 1)
        })
        .collect();
    for (spare, fuel) in [0, 6, 10, 14].into_iter().enumerate() {
        let mut failed = Vec::new();
        for &z in &pending {
            let mut probe = Probe {
                n,
                atlas,
                path: vec![],
                gap: Gap::open(),
            };
            probe.visit(Ray(z, 1), fuel, spare);
            if !probe.gap.done(z as i128, m as i128, bases) {
                failed.push(z);
            }
        }
        println!(
            "mod {m}: {} checked, {} unresolved",
            pending.len(),
            failed.len()
        );
        if failed.is_empty() {
            return;
        }
        pending = failed
            .into_iter()
            .flat_map(|z| (0..n).map(move |i| z + i * m))
            .collect();
        m *= n;
    }
    panic!("uncovered classes: {:?}", &pending[..pending.len().min(12)]);
}

// Recover the exact effect of a word fixing (1,1). Normalizing by
// the row sum gives (B+d,B) ↦ (B+(f+sign)d/t,B+fd/t).
fn fixed_word(n: usize, word: &str) -> (usize, isize, isize) {
    let mut a = Ray(1, 0);
    let mut b = Ray(1, 1);
    for letter in word.bytes() {
        let step = match letter {
            b'U' => Upper,
            b'I' => Invert(1, n),
            _ => unreachable!(),
        };
        a = a.apply(step);
        b = b.apply(step);
    }
    assert_eq!(b.0, b.1);
    let gap = a.0.abs_diff(a.1);
    assert_eq!(b.0 % gap, 0);
    assert_eq!(a.1 % gap, 0);
    let sign = if a.0 > a.1 { 1 } else { -1 };
    (b.0 / gap, (a.1 / gap).try_into().unwrap(), sign)
}

// Record both coefficients of c, starting with d = power*c.
fn returns(n: usize, power: usize) -> BTreeSet<Ray> {
    let mut words = vec![(power, 0_isize, 1_isize)];
    let mut exits = BTreeSet::new();
    let spellings: &[&str] = match n {
        4 => &["UUUI", "UIUUI"],
        6 => &["UUUUUI", "UIUUUI", "UUIUUUUI"],
        _ => unreachable!(),
    };
    let choices: Vec<_> = spellings.iter().map(|w| fixed_word(n, w)).collect();
    while let Some((s, a, sign)) = words.pop() {
        let b = a + sign * s as isize;
        exits.insert(Ray(b.try_into().unwrap(), a.try_into().unwrap()));
        for &(t, f, delta) in &choices {
            if s % t == 0 {
                words.push((s / t, a + sign * f * (s / t) as isize, sign * delta));
            }
        }
    }
    exits
}

fn deep(n: usize, atlas: &Atlas, cut: usize) {
    let exits = returns(n, cut / n);
    let m = atlas.level.two.modulus * atlas.level.three.modulus;
    let mut worst = 0;
    for c in 1..m {
        if c % n == 0 {
            continue;
        }
        let best = exits
            .iter()
            .flat_map(|&Ray(a, b)| atlas.prices(Ray(1 + a * c, 1 + b * c)))
            .map(|price| price.0 + price.1)
            .min()
            .unwrap();
        worst = worst.max(best);
    }
    let unit = atlas.height.0;
    println!("{} returns: worst price {worst}/{unit}", exits.len());
    assert!((2 * n - 1) * worst < n * n * unit);
}

fn small(n: usize) -> BTreeSet<Ray> {
    let pivot = Ray(5, 3);
    let mut bases = BTreeSet::new();
    let mut open = VecDeque::from([pivot]);
    while let Some(r) = open.pop_front() {
        if r.0.max(r.1) > 550 || !bases.insert(r) {
            continue;
        }
        if r.0 > r.1 {
            open.push_back(Ray(r.0 - r.1, r.1));
        }
        open.push_back(r.apply(Move::reciprocal(n, r)));
    }
    assert!(bases.contains(&Ray(1, 1)));
    let mut seen = BTreeSet::new();
    let mut open = VecDeque::from([(pivot, false)]);
    while let Some((r, odd)) = open.pop_front() {
        if r.0.max(r.1) > 550 || !seen.insert((r, odd)) {
            continue;
        }
        open.push_back((r.apply(Upper), odd));
        open.push_back((r.apply(Move::reciprocal(n, r)), !odd));
    }
    assert!(seen.contains(&(pivot, true)));
    let threshold = if n == 3 { 2 } else { 1 };
    for b in threshold + 1..=threshold * n * (2 * n - 1) {
        for mut a in b + 1..2 * b {
            if gcd(a, b) > 1 {
                continue;
            }
            while a / gcd(n, a) <= threshold {
                a += b;
            }
            assert!(seen.contains(&(Ray(a, b), false)));
        }
    }
    bases
}

fn main() {
    third_reciprocal::verify(&small(3));
    for (n, depth, h) in [(4_usize, 9, 6), (6, 7, 4)] {
        let atlas = Atlas::build(n, depth);
        let bases = small(n);
        shallow(n, &atlas, n.pow(h), &bases);
        deep(n, &atlas, n.pow(h));
    }
}
