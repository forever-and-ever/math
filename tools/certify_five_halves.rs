//! The finite forward cover for MatrixMortality.FiveHalves.
//!
//! Run on a 64-bit host with overflow checks enabled. The infinite ball
//! at one is handled by FiveHalves.near. All other required classes must
//! have an empty interval of real ratios left after the strict cuts.

use std::array::from_fn;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

const LEVEL: usize = 390_625; // 5^8
const CLASSES: usize = LEVEL + LEVEL / 5;
const GRID: usize = 10_000_000;
const SCALE: usize = 1_000_000;
const EXTRA: usize = 14;

fn rounded(n: usize) -> usize {
    (665_857 * n).div_ceil(941_664)
}

struct Line {
    inverse: Vec<usize>,
}

impl Line {
    fn new() -> Self {
        let mut inverse = vec![0; LEVEL];
        for (x, slot) in inverse.iter_mut().enumerate() {
            if x % 5 == 0 {
                continue;
            }
            let mut y = 1;
            let mut base = x;
            let mut n = LEVEL - LEVEL / 5 - 1;
            while n > 0 {
                if n % 2 == 1 {
                    y = y * base % LEVEL;
                }
                n /= 2;
                base = base * base % LEVEL;
            }
            assert_eq!(x * y % LEVEL, 1);
            *slot = y;
        }
        Self { inverse }
    }

    fn class(&self, a: usize, b: usize) -> usize {
        let i = self.inverse[b % LEVEL];
        if i != 0 {
            return (a % LEVEL) * i % LEVEL;
        }
        let j = self.inverse[a % LEVEL];
        assert_ne!(j, 0);
        LEVEL + (b % LEVEL) * j % LEVEL / 5
    }

    fn lift(i: usize) -> (usize, usize) {
        if i < LEVEL {
            (i, 1)
        } else {
            (1, 5 * (i - LEVEL))
        }
    }
}

fn stop(i: usize) -> bool {
    i < LEVEL && i % 5 != 0 && i % 625 != 624
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Price(usize, usize);

type Hull = Vec<Price>;

const LIMIT: usize = 60 * GRID;

fn cross(Price(a, b): Price, Price(c, d): Price, Price(e, f): Price) -> i128 {
    let diff = |x: usize, y: usize| x as i128 - y as i128;
    diff(c, a) * diff(f, b) - diff(d, b) * diff(e, a)
}

// Discarding offers can never produce a false certificate.
fn trim(h: &mut Hull) {
    h.sort_unstable();
    let mut n = 0;
    for j in 0..h.len() {
        let p = h[j];
        if p.0 + p.1 > LIMIT || (n != 0 && h[n - 1].1 <= p.1) {
            continue;
        }
        while n >= 2 && cross(h[n - 2], h[n - 1], p) <= 0 {
            n -= 1;
        }
        h[n] = p;
        n += 1;
    }
    h.truncate(n);
}

// Check a direct witness: one cheaper vertex or a mixture of two.
// This check is independent of how we propose common prices.
fn covers(h: &[Price], Price(x, y): Price) -> bool {
    let k = h.partition_point(|p| p.0 <= x);
    if k == 0 {
        return false;
    }
    let Price(a, b) = h[k - 1];
    if b <= y {
        return true;
    }
    if k == h.len() {
        return false;
    }
    let Price(c, d) = h[k];
    (c - x) * b + (x - a) * d <= (c - a) * y
}

fn crossing(p: Price, u: Price, r: Price, v: Price) -> Option<Price> {
    let (a, b) = (cross(p, u, r), cross(p, u, v));
    let (c, d) = (cross(r, v, p), cross(r, v, u));
    if (a > 0) == (b > 0) || (c > 0) == (d > 0) {
        return None;
    }
    let interpolate = |x: usize, y: usize| {
        let num = (y as i128 * c - x as i128 * d).unsigned_abs();
        usize::try_from(num.div_ceil((c - d).unsigned_abs())).expect("crossing on grid")
    };
    Some(Price(interpolate(p.0, u.0), interpolate(p.1, u.1)))
}

fn intersect(a: &[Price], b: &[Price]) -> Hull {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let edge = |h: &[Price], i: usize| match i {
        0 => Price(h[0].0, LIMIT + 1),
        j if j > h.len() => Price(LIMIT + 1, h[j - 2].1),
        j => h[j - 1],
    };
    let mut mix = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let (p, u) = (edge(a, i), edge(a, i + 1));
        let (r, v) = (edge(b, j), edge(b, j + 1));
        mix.extend(crossing(p, u, r, v));
        if u.0 <= v.0 {
            if covers(b, u) {
                mix.push(u);
            }
            i += 1;
        }
        if v.0 <= u.0 {
            if covers(a, v) {
                mix.push(v);
            }
            j += 1;
        }
    }
    trim(&mut mix);
    mix
}

enum Turn {
    Pay([usize; 5]),
    Borrow(usize),
}

struct Moves {
    shift: usize,
    lower: usize,
    turn: Turn,
}

impl Moves {
    fn new(line: &Line, i: usize) -> Self {
        let (a, b) = Line::lift(i);
        let shift = line.class(a + b, b);
        let lower = line.class(a, b + 2 * a);
        let turn = if a % 5 == 0 {
            assert_eq!(b, 1);
            Turn::Pay(from_fn(|k| line.class(1, 2 * (a / 5) + k * (LEVEL / 5))))
        } else {
            Turn::Borrow(line.class(5 * b, 2 * a))
        };
        Self { shift, lower, turn }
    }

    fn improve(&self, prices: &[Hull], i: usize) -> Hull {
        let mut next = prices[i].clone();
        for &Price(x, y) in &prices[self.shift] {
            next.push(Price(x, x + y));
        }
        for &Price(x, y) in &prices[self.lower] {
            next.push(Price(x + 2 * y, y));
        }
        match self.turn {
            Turn::Borrow(dst) => {
                for &Price(x, y) in &prices[dst] {
                    next.push(Price(rounded(2 * y), rounded(5 * x)));
                }
            }
            Turn::Pay(dsts) => {
                let mut common = prices[dsts[0]].clone();
                for &j in &dsts[1..] {
                    common = intersect(&common, &prices[j]);
                    if common.is_empty() {
                        break;
                    }
                }
                for p in common {
                    assert!(dsts.iter().all(|&j| covers(&prices[j], p)));
                    next.push(Price(rounded(2 * p.1).div_ceil(5), rounded(p.0)));
                }
            }
        }
        trim(&mut next);
        next
    }
}

fn prices(line: &Line) -> Vec<Hull> {
    let mut rows = vec![Hull::new(); CLASSES];
    let mut parents = vec![Vec::new(); CLASSES];
    let moves: Vec<_> = (0..CLASSES).map(|i| Moves::new(line, i)).collect();
    for (i, moves) in moves.iter().enumerate() {
        if stop(i) {
            rows[i].push(Price(GRID, 3 * GRID));
        }
        parents[moves.shift].push(i);
        parents[moves.lower].push(i);
        match moves.turn {
            Turn::Pay(dsts) => {
                for j in dsts {
                    parents[j].push(i);
                }
            }
            Turn::Borrow(j) => parents[j].push(i),
        }
    }
    let mut todo: Vec<_> = (0..CLASSES).collect();
    let mut queued = vec![false; CLASSES];
    for _ in 0..61 {
        let mut more = Vec::new();
        for i in todo {
            let row = moves[i].improve(&rows, i);
            if row != rows[i] {
                rows[i] = row;
                for &j in &parents[i] {
                    if !queued[j] {
                        queued[j] = true;
                        more.push(j);
                    }
                }
            }
        }
        for &j in &more {
            queued[j] = false;
        }
        todo = more;
    }
    rows
}

// Closed interval of ratios not yet covered. The right endpoint 1/0
// means infinity. Equality at an internal endpoint is not a strict cut.
#[derive(Clone, Copy)]
struct Gap {
    lo: (usize, usize),
    hi: (usize, usize),
}

fn less((x, y): (usize, usize), (z, w): (usize, usize)) -> bool {
    (x as u128) * (w as u128) < (y as u128) * (z as u128)
}

impl Gap {
    const ALL: Self = Self {
        lo: (0, 1),
        hi: (1, 0),
    };

    fn close(&mut self, p: usize, q: usize) -> bool {
        const BASE: usize = SCALE * GRID;
        if p >= BASE && q >= 3 * BASE {
            return false;
        }
        if p <= BASE && q <= 3 * BASE {
            return true;
        }
        if p < BASE {
            let end = (q - 3 * BASE, BASE - p);
            if less(end, self.hi) {
                self.hi = end;
            }
        } else {
            let start = (3 * BASE - q, p - BASE);
            if less(self.lo, start) {
                self.lo = start;
            }
        }
        less(self.hi, self.lo)
    }

    fn focus(self) -> usize {
        if less((2, 1), self.lo) {
            20
        } else if less(self.hi, (1, 2)) {
            5
        } else {
            10
        }
    }
}

// Apply U^i L^j U^k then the reciprocal, with one factor of five paid.
// Before rounding and the parity charge this acts by [a b; 2c/5 2d/5].
#[derive(Clone, Copy)]
struct Cut {
    a: usize,
    b: usize,
    c: usize,
    d: usize,
}

impl Cut {
    fn lists(wide: bool) -> [Vec<Self>; 25] {
        from_fn(|index| {
            let (u, v) = (index / 5, index % 5);
            let mut cuts = Vec::new();
            for i in 0..=if wide { 2 } else { 1 } {
                for j in i.min(1)..=if wide { 5 } else { 2 } {
                    let (a, b) = (2 * j, 1 + 2 * j * i);
                    if (a * u + b * v) % 5 == 0 {
                        continue;
                    }
                    for k in 0..=if wide && j == 0 { 20 } else { 9 } {
                        let (c, d) = (1 + k * a, i + k * b);
                        if (c * u + d * v) % 5 == 0 {
                            cuts.push(Self { a, b, c, d });
                        }
                    }
                }
            }
            cuts
        })
    }

    fn apply(self, x: usize, y: usize) -> (usize, usize) {
        (self.a * x + self.b * y, self.c * x + self.d * y)
    }

    fn charge(self, x: usize, y: usize) -> (usize, usize) {
        let (p, q) = self.apply(x, y);
        (rounded(p), rounded(2 * q).div_ceil(5))
    }
}

// With k digits consumed and original ratio z0 + 5^k t, the current
// projective pair is base + t * slope. The columns bound the real action
// on inputs multiplied by their respective parity rates.
#[derive(Clone, Copy)]
struct Prefix {
    base: (usize, usize),
    slope: (usize, usize),
    left: (usize, usize),
    right: (usize, usize),
}

impl Prefix {
    const START: Self = Self {
        base: (0, 1),
        slope: (1, 0),
        left: (SCALE, 0),
        right: (0, SCALE),
    };

    fn residue(self, t: usize) -> (usize, usize) {
        (
            self.base.0 + self.slope.0 * t,
            self.base.1 + self.slope.1 * t,
        )
    }

    fn extend(self, cut: Cut, digit: usize, modulus: usize) -> Self {
        let (u, v) = self.residue(digit);
        let (x, y) = cut.apply(u, v);
        assert_ne!(x % 5, 0);
        assert_eq!(y % 5, 0);
        let (a, b) = cut.apply(self.slope.0, self.slope.1);
        Self {
            base: (x % modulus, 2 * (y / 5) % modulus),
            slope: (5 * a % modulus, 2 * b % modulus),
            left: cut.charge(self.left.0, self.left.1),
            right: cut.charge(self.right.0, self.right.1),
        }
    }

    fn close(self, table: &Table, tail: usize, gap: &mut Gap) -> bool {
        let a = self.base.0 + self.slope.0 % LEVEL * tail;
        let b = self.base.1 + self.slope.1 % LEVEL * tail;
        for &Price(x, y) in &table.rows[table.line.class(a, b)] {
            let p = self.left.0 * x + self.left.1 * y;
            let q = self.right.0 * x + self.right.1 * y;
            if gap.close(p, q) {
                return true;
            }
        }
        false
    }
}

struct Table {
    line: Line,
    rows: Vec<Hull>,
    narrow: [Vec<Cut>; 25],
    wide: [Vec<Cut>; 25],
}

struct Pick {
    rank: usize,
    parent: usize,
    cut: Cut,
}

struct Search {
    levels: [Vec<Prefix>; EXTRA + 1],
    picks: Vec<Pick>,
    split: [usize; EXTRA],
    budget: usize,
    width: usize,
}

impl Search {
    fn new() -> Self {
        let mut levels = from_fn(|_| Vec::new());
        levels[0].push(Prefix::START);
        Self {
            levels,
            picks: Vec::new(),
            split: [0; EXTRA],
            budget: 0,
            width: 0,
        }
    }

    // Selection controls search cost only. A pruned or exhausted list
    // cannot certify a gap. Each retained prefix is replayed exactly.
    fn expand(&mut self, d: usize, table: &Table, digit: usize, gap: Gap) {
        let (past, future) = self.levels.split_at_mut(d + 1);
        let parents = &past[d];
        let children = &mut future[0];
        let focus = gap.focus();
        let lists = if d < 3 { &table.wide } else { &table.narrow };
        self.picks.clear();
        for (parent, &p) in parents.iter().enumerate() {
            let (u, v) = p.residue(digit);
            let a = p.left.0 * focus + p.right.0 * 10;
            let b = p.left.1 * focus + p.right.1 * 10;
            for &cut in &lists[5 * (u % 5) + v % 5] {
                let (x, y) = cut.apply(a, b);
                let rank = 3 * x + 2 * y;
                if rank <= 45_000 * SCALE {
                    self.picks.push(Pick { rank, parent, cut });
                }
            }
        }
        let size = self.width.min(220 << d);
        if self.picks.len() > size {
            self.picks.select_nth_unstable_by_key(size, |p| p.rank);
            self.picks.truncate(size);
        }
        children.clear();
        let modulus = LEVEL * 5usize.pow((EXTRA - d - 1) as u32);
        children.extend(
            self.picks
                .iter()
                .map(|p| parents[p.parent].extend(p.cut, digit, modulus)),
        );
    }

    fn prove(&mut self, d: usize, table: &Table, tail: usize, mut gap: Gap) -> bool {
        let layer = &self.levels[d];
        if layer.iter().any(|p| p.close(table, tail, &mut gap)) {
            return true;
        }
        if d == EXTRA || layer.is_empty() || self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        self.split[d] += 1;
        self.expand(d, table, tail % 5, gap);
        (0..5).all(|i| self.prove(d + 1, table, tail / 5 + i * (LEVEL / 5), gap))
    }

    fn certify(&mut self, table: &Table, z: usize) -> bool {
        for (width, budget) in [(540, 4_000), (3_200, 100_000)] {
            self.split.fill(0);
            self.width = width;
            self.budget = budget;
            if self.prove(0, table, z, Gap::ALL) {
                return true;
            }
        }
        false
    }
}

fn main() {
    let line = Line::new();
    let table = Table {
        rows: prices(&line),
        line,
        narrow: Cut::lists(false),
        wide: Cut::lists(true),
    };
    let cursor = AtomicUsize::new(0);
    let workers = thread::available_parallelism()
        .expect("worker count")
        .get()
        .min(16);
    let mut total = [0usize; EXTRA];
    let mut checked = 0;
    let mut missing = Vec::new();
    thread::scope(|scope| {
        let mut handles = Vec::new();
        for _ in 0..workers {
            handles.push(scope.spawn(|| {
                let mut search = Search::new();
                let mut count = 0;
                let mut failures = Vec::new();
                let mut splits = [0usize; EXTRA];
                loop {
                    let z = cursor.fetch_add(1, Ordering::Relaxed);
                    if z >= LEVEL {
                        break;
                    }
                    if !stop(z) || z % 3125 == 1 {
                        continue;
                    }
                    count += 1;
                    if search.certify(&table, z) {
                        for (t, n) in splits.iter_mut().zip(search.split) {
                            *t += n;
                        }
                    } else {
                        failures.push(z);
                    }
                }
                (count, splits, failures)
            }));
        }
        for handle in handles {
            let (count, splits, failures) = handle.join().expect("cover worker");
            checked += count;
            for (t, n) in total.iter_mut().zip(splits) {
                *t += n;
            }
            missing.extend(failures);
        }
    });
    assert_eq!(checked, LEVEL - LEVEL / 5 - LEVEL / 625 - LEVEL / 3125);
    missing.sort_unstable();
    assert!(missing.is_empty(), "uncovered classes: {missing:?}");
    println!("5/2: {checked} roots, splits from level eight {total:?}");
}
