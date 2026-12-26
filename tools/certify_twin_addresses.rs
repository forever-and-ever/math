//! Finite checks for the binary and ternary addresses in audits/twin-addresses.md.

use std::collections::{BTreeSet, HashMap};
use std::num::Wrapping;

type Bits = Wrapping<u128>;

fn bit(n: usize) -> Bits {
    Wrapping(1 << n)
}

fn mask(n: usize) -> Bits {
    bit(n) - Wrapping(1)
}

// Newton doubling in the binary residue ring.
fn inverse(q: Bits) -> Bits {
    assert_eq!(q.0 % 2, 1);
    let mut x = Wrapping(1);
    for _ in 0..7 {
        x *= Wrapping(2) - q * x;
    }
    assert_eq!(x * q, Wrapping(1));
    x
}

#[derive(Clone, Copy)]
struct Address {
    y: Bits,
    t: usize,
}

struct Reader {
    end: usize,
    modulus: usize,
    powers: Vec<usize>,
    digits: Vec<Bits>,
    // Only failures are cached. For a fixed address and length,
    // failure from a lower floor dominates failure from a higher one.
    dead: HashMap<(Bits, usize, usize), usize>,
}

impl Reader {
    fn new(end: usize, height: usize, ternary: usize, binary: Bits) -> Self {
        let modulus = 3_usize.pow(u32::try_from(end).unwrap());
        let mut powers = vec![1; height + 1];
        let mut digits = vec![Wrapping(0); height + 1];
        for h in 1..=height {
            powers[h] = powers[h - 1] * ternary % modulus;
            digits[h] = Wrapping(1) + binary * digits[h - 1];
        }
        Self {
            end,
            modulus,
            powers,
            digits,
            dead: HashMap::new(),
        }
    }

    fn hit(&mut self, v: usize, Address { y, t }: Address, floor: usize) -> bool {
        if t == 0 && floor <= self.end {
            return true;
        }
        if v == 0 {
            return false;
        }
        let key = (y, t, v);
        if self.dead.get(&key).is_some_and(|&low| low <= floor) {
            return false;
        }
        let first = floor + ((floor ^ (y.0 as usize)) & 1);
        for h in (first..=(self.end + v).min(self.digits.len() - 1)).step_by(2) {
            let u = (t + self.modulus - self.powers[h]) % self.modulus;
            let rest = Address {
                y: ((y - self.digits[h]) & mask(v)) >> 1,
                t: u / 2 + (u % 2) * self.modulus.div_ceil(2),
            };
            if self.hit(v - 1, rest, h.saturating_sub(1)) {
                return true;
            }
        }
        self.dead.insert(key, floor);
        false
    }

    fn misses(&mut self, v: usize, x: Address) -> bool {
        !self.hit(v, x, 0)
    }
}

fn lift_bits(gaps: &mut Vec<Address>, v: usize, reader: &mut Reader) {
    *gaps = gaps
        .iter()
        .flat_map(|&x| {
            [
                x,
                Address {
                    y: x.y + bit(v - 1),
                    ..x
                },
            ]
        })
        .filter(|&x| reader.misses(v, x))
        .collect();
}

fn lift_trit(gaps: &mut Vec<Address>, m: usize) {
    *gaps = gaps
        .iter()
        .flat_map(|&x| {
            (0..3).map(move |j| Address {
                t: x.t + j * m,
                ..x
            })
        })
        .collect();
}

fn units() -> Vec<Address> {
    [1, 2].map(|t| Address { t, y: Wrapping(0) }).to_vec()
}

fn budget(q: u128, k: u32) -> usize {
    let mut v = 0;
    let mut cost = 3_u128.pow(k);
    let ceiling = (2 * q).pow(k);
    while 2 * cost < ceiling {
        v += 1;
        cost *= 2;
    }
    v
}

// An exact suffix table for the three small denominators. Row b, column t
// stores one plus the largest possible starting height, or zero.
// The ternary contribution is weighted by its position in the full word.
struct Suffix {
    cells: Vec<u8>,
    size: usize,
    cut: usize,
}

impl Suffix {
    fn build(r: &Reader, v: usize) -> Self {
        let m = r.modulus;
        let mut cells = vec![0; m];
        cells[0] = u8::try_from(r.end + 1).unwrap();
        let mut size = 1;
        let mut cut = v;
        while cut > 0 && 2 * size * m <= 1_950_000_000 {
            cut -= 1;
            size *= 2;
            let mut next = vec![0; size * m];
            for h in 0..=r.end + v - cut {
                let add = (r.powers[h] << cut) % m;
                let digit = (r.digits[h].0 as usize) & (size - 1);
                let threshold = u8::try_from(h.max(1)).unwrap();
                let entry = u8::try_from(h + 1).unwrap();
                for b in (digit % 2..size).step_by(2) {
                    let i = (b.wrapping_sub(digit) & (size - 1)) >> 1;
                    let from = &cells[i * m..(i + 1) * m];
                    let to = &mut next[b * m..(b + 1) * m];
                    let (left, right) = to.split_at_mut(add);
                    let (head, tail) = from.split_at(m - add);
                    for (src, dest) in [(head, right), (tail, left)] {
                        for (&x, out) in src.iter().zip(dest) {
                            if x >= threshold {
                                *out = entry;
                            }
                        }
                    }
                }
            }
            cells = next;
        }
        Self { cells, size, cut }
    }

    fn hit(&self, r: &Reader, j: usize, floor: usize, y: usize, t: usize) -> bool {
        let m = r.modulus;
        if j == self.cut {
            return usize::from(self.cells[(y & (self.size - 1)) * m + t]) > floor;
        }
        let first = floor + ((floor ^ y) & 1);
        (first..r.digits.len()).step_by(2).any(|h| {
            let rest = y.wrapping_sub(r.digits[h].0 as usize) >> 1;
            let odd = (t + m - (r.powers[h] << j) % m) % m;
            self.hit(r, j + 1, h.saturating_sub(1), rest, odd)
        })
    }
}

fn ground(q: usize, loan: usize, last: usize) {
    let a = Wrapping(3) * inverse(Wrapping(q as u128));
    let mut gaps = vec![Address {
        y: Wrapping(0),
        t: 0,
    }];
    let mut v = 0;
    let mut m = 1;
    for k in 1..=last {
        let total = budget(q as u128, u32::try_from(k).unwrap());
        let end = k + loan;
        let modulus = 3_usize.pow(u32::try_from(end).unwrap());
        let t = (0..modulus)
            .find(|&x| x * q % modulus == 3 % modulus)
            .unwrap();
        let r = Reader::new(end, end + total, t, a);
        let suffix = Suffix::build(&r, total);
        let mut next = Vec::new();
        for x in gaps {
            for b in (x.y.0..1 << total).step_by(1 << v) {
                let y = Wrapping(b) * (r.digits[loan + 1] - r.digits[loan]) - r.digits[loan];
                for t in (x.t..3 * m).step_by(m) {
                    if !suffix.hit(&r, 0, loan, y.0 as usize, t * r.powers[loan] % modulus) {
                        next.push(Address { y: Wrapping(b), t });
                    }
                }
            }
        }
        v = total;
        m *= 3;
        gaps = next;
        println!("q={q} k={k} v={v} holes={}", gaps.len());
    }
    assert!(gaps.is_empty());
}

fn individual(q: u128) -> u32 {
    let a = Wrapping(3) * inverse(Wrapping(q));
    let mut gaps = vec![Address {
        y: Wrapping(0),
        t: 0,
    }];
    let mut v = 0;
    for k in 1..=5 {
        let m = 3_usize.pow(k);
        let t = (0..m)
            .find(|&x| x as u128 * q % m as u128 == 3 % m as u128)
            .unwrap();
        let mut reader = Reader::new(k as usize, 8, t, a);
        lift_trit(&mut gaps, m / 3);
        gaps.retain(|&x| reader.misses(v, x));
        while !gaps.is_empty() && v < budget(q, k) {
            v += 1;
            lift_bits(&mut gaps, v, &mut reader);
        }
        if gaps.is_empty() {
            return k;
        }
    }
    panic!("unread address at q={q}");
}

// At small delay lift the binary slope and the binary address together.
// A failure at the one-trit budget pins down q in an interval.
fn small_delay() {
    let mut gaps = vec![(Wrapping(0), units())];
    let mut cases = BTreeSet::new();
    for v in 1..=21 {
        let mut next = Vec::new();
        for (a, ys) in gaps {
            for b in [a, a + bit(v - 1)] {
                if b.0 % 2 == 0 || v >= 9 && (b.0 % 512 == 1 || b.0 % 512 == 511) {
                    continue;
                }
                let mut left = ys.clone();
                lift_bits(&mut left, v, &mut Reader::new(1, 6, 0, b));
                if left.is_empty() {
                    continue;
                }
                let q = (Wrapping(3) * inverse(b)) & mask(v);
                for j in [0, 1, 2] {
                    let d = q + bit(v) * Wrapping(j);
                    if d.0 > 13 && !d.0.is_multiple_of(3) && d.0 > 3 << (v - 1) {
                        cases.insert(d.0);
                    }
                }
                next.push((b, left));
            }
        }
        gaps = next;
    }
    assert!(gaps.is_empty());
    for &q in &cases {
        individual(q);
    }
    println!("small delay: {} finite denominators", cases.len());
}

// An unbroken run of the same bit forces a stationary carry.
// For two rows, the low height also contributes its derivative upstairs.
#[derive(Clone, Copy, Debug)]
struct Root {
    sign: i32,
    r: i32,
}

fn base(sign: i32, h: i32) -> i32 {
    if sign == 1 {
        h
    } else {
        h % 2
    }
}

fn derivative(sign: i32, h: i32) -> i32 {
    if sign == 1 {
        h * (h - 1) / 2
    } else {
        (1 - 2 * (h % 2)) * (h / 2)
    }
}

impl Root {
    fn parameters(self, order: usize) -> (usize, usize) {
        // maximum height, paired run length
        match (self.sign, self.r, order) {
            (1, _, 1) => (3, 6),
            (1, _, 2) => (4, 10),
            (-1, 3, 1) => (3, 5),
            (-1, 3, 2) => (4, 8),
            (-1, _, _) => (5, 5),
            _ => unreachable!(),
        }
    }

    fn stationary(self, order: usize) {
        let (cap, length) = self.parameters(order);
        let h = i32::try_from(cap).unwrap();
        let g = |i| base(self.sign, i);
        let inc = |i| self.r * derivative(self.sign, i);
        let top = if self.sign == 1 { h } else { 1 };
        let lo = (0..=h).map(inc).min().unwrap();
        let hi = top + (0..=h).map(inc).max().unwrap();
        for x in i32::from(self.sign == 1)..=1 {
            for y in i32::from(self.sign == 1)..=1 {
                let mut live = BTreeSet::new();
                for c in 0..top {
                    for d in lo..hi {
                        live.insert((c, d, 0, 0));
                    }
                }
                for _ in 0..length {
                    let mut next = BTreeSet::new();
                    for (c, d, floor, upper) in live {
                        for i in floor..=h {
                            for j in upper..=h {
                                let a = c + g(i) - x;
                                let b = d + g(j) + inc(i) - y;
                                if a % 2 == 0 && b % 2 == 0 && (a / 2, b / 2) != (c, d) {
                                    next.insert((a / 2, b / 2, (i - 1).max(0), (j - 1).max(0)));
                                }
                            }
                        }
                    }
                    live = next;
                }
                assert!(live.is_empty(), "{self:?} {order} {x} {y}");
            }
        }
    }

    fn slope(self, n: usize) -> Bits {
        signed(self.sign) + signed(self.r) * bit(n)
    }

    fn shapes(self, n: usize, l: usize) -> Vec<Bits> {
        let mut shapes = vec![mask(n + l)];
        match (self.sign, self.r) {
            (-1, -1) => shapes.push(Wrapping(0)),
            (-1, 1) => {
                shapes.extend((l..n + l).map(mask));
                shapes.extend((n..=n + l).map(|i| mask(i) - Wrapping(1)));
            }
            _ => {}
        }
        shapes
    }

    fn check(self, order: usize) {
        let (cap, length) = self.parameters(order);
        self.stationary(order);
        let period = if order == 1 { 2 } else { 6 };
        let tail = if order == 1 { 4 } else { 12 };
        let parts = if self.r == 1 { 2 } else { 1 };
        let single = if self.sign == 1 { 2 * cap - 1 } else { 1 };
        let first = if order == 1 { 4 } else { 3 };
        for l in 6..=tail + parts * (length + period - 1) {
            for gap in first..=tail + parts * (single + period - 1) {
                let n = l + gap;
                if order == 1 {
                    self.step(n, l, cap);
                } else {
                    for p in [3, 6] {
                        self.finish(n, l, p, cap);
                    }
                }
            }
        }
        println!("root {self:?}, order {order}");
    }

    fn start(self, n: usize, l: usize) -> Vec<Address> {
        self.shapes(n, l)
            .into_iter()
            .flat_map(|y| [1, 2].map(|t| Address { y, t }))
            .collect()
    }

    fn step(self, n: usize, l: usize, height: usize) {
        let s = n + l;
        let allowed = self.shapes(n, l + 1);
        for u in 0..16 {
            let a = self.slope(n) + Wrapping(u) * bit(s);
            let mut r = Reader::new(1, height, 0, a);
            let mut gaps = self.start(n, l);
            for v in s + 1..=s + 4 {
                lift_bits(&mut gaps, v, &mut r);
            }
            for x in gaps {
                assert!(
                    u % 2 == 0 && allowed.contains(&(x.y & mask(s + 1))),
                    "lift {self:?} n={n} l={l} u={u}"
                );
            }
        }
    }

    fn finish(self, n: usize, l: usize, p: usize, height: usize) {
        let s = n + l;
        let mut slopes = Vec::new();
        if n - l > 3 {
            for c in 12..=24 {
                if c % 3 == 0 {
                    continue;
                }
                let q = (Wrapping(c) * bit(l) - Wrapping(3) * signed(self.r)) * bit(n)
                    + Wrapping(3) * signed(self.sign);
                if q.0 % 3 == p as u128 / 3 {
                    slopes.push(Wrapping(3) * inverse(q));
                }
            }
        }
        let mut frontier = vec![(self.slope(n) & mask(s), self.start(n, l))];
        for d in 1..=12 {
            let v = s + d;
            let mut next = Vec::new();
            for (prefix, ys) in frontier {
                for a in [prefix, prefix + bit(v - 1)] {
                    if n - l > 3 && !slopes.iter().any(|&q| q & mask(v) == a) {
                        continue;
                    }
                    let mut gaps = ys.clone();
                    if d == 4 {
                        lift_trit(&mut gaps, 3);
                    }
                    let k = if d <= 3 { 1 } else { 2 };
                    lift_bits(&mut gaps, v, &mut Reader::new(k, height, p, a));
                    if !gaps.is_empty() {
                        next.push((a, gaps));
                    }
                }
            }
            frontier = next;
        }
        assert!(frontier.is_empty(), "finish {self:?} n={n} l={l} p={p}");
    }
}

fn signed(n: i32) -> Bits {
    let x = Wrapping(u128::from(n.unsigned_abs()));
    if n < 0 {
        -x
    } else {
        x
    }
}

// Determinize the low row at the limiting slope. The nondeterministic
// state is carry, residual trit and minimum permitted next height.
fn run_count(sign: i32) {
    let mut todo = Vec::new();
    let mut seen = BTreeSet::new();
    for t in [1, 2] {
        todo.push((vec![(0, t, 0)], 2, 0));
    }
    while let Some((live, last, runs)) = todo.pop() {
        'bit: for b in 0..=1 {
            let mut next = BTreeSet::new();
            for &(c, t, floor) in &live {
                for h in floor..=5 {
                    let a = c + base(sign, h);
                    if a % 2 != b {
                        continue;
                    }
                    let u = 2 * (t + 3 - i32::from(h == 0)) % 3;
                    if u == 0 && h <= 2 {
                        continue 'bit;
                    }
                    next.insert((a / 2, u, (h - 1).max(0)));
                }
            }
            let count = runs + i32::from(last != b);
            assert!(count <= 4);
            let node = (next.into_iter().collect(), b, count);
            if seen.insert(node.clone()) {
                todo.push(node);
            }
        }
    }
}

fn start_shapes(sign: i32) {
    let limit = if sign == 1 { 49 } else { 17 };
    for n in 9..=limit {
        let mut low = Reader::new(1, 5, 0, signed(sign));
        let mut gaps = units();
        for j in 1..=n {
            lift_bits(&mut gaps, j, &mut low);
        }
        let mut frontier = vec![(signed(sign) & mask(n + 1), gaps)];
        for j in 1..=9 {
            let mut next = Vec::new();
            for (b, ys) in frontier {
                let choices = if j == 1 {
                    vec![b ^ bit(n)]
                } else {
                    vec![b, b + bit(n + j - 1)]
                };
                for a in choices {
                    let mut holes = ys.clone();
                    lift_bits(&mut holes, n + j, &mut Reader::new(1, 5, 0, a));
                    if !holes.is_empty() {
                        next.push((a, holes));
                    }
                }
            }
            frontier = next;
        }
        for (a, ys) in frontier {
            let r = i32::try_from(((a - signed(sign)) >> n).0 % 64).unwrap();
            let r = if r >= 32 { r - 64 } else { r };
            assert!(r == -1 || sign == -1 && (r == 1 || r == 3));
            let allowed = Root { sign, r }.shapes(n, 6);
            assert!(ys.iter().all(|x| allowed.contains(&(x.y & mask(n + 6)))));
        }
    }
}

fn small_multiplier(sign: i32) {
    let limit = if sign == 1 { 73 } else { 41 };
    for n in 9..=limit {
        for w in (1..768).step_by(2).filter(|w| w % 3 != 0) {
            let q = (bit(n) * Wrapping(w) + Wrapping(3) * signed(sign)).0;
            if n < 18 {
                individual(q);
                continue;
            }
            let a = Wrapping(3) * inverse(Wrapping(q));
            let mut gaps = units();
            let mut low = Reader::new(1, 5, 0, a);
            let v = budget(q, 1);
            for j in 1..=v {
                lift_bits(&mut gaps, j, &mut low);
            }
            let mut high = Reader::new(2, 5, 3 * usize::try_from(q % 3).unwrap(), a);
            lift_trit(&mut gaps, 3);
            for j in v + 1..=n + 16 {
                lift_bits(&mut gaps, j, &mut high);
            }
            assert!(gaps.is_empty(), "multiplier {w} n={n} sign={sign}");
        }
    }
    println!("short multipliers: {sign}");
}

fn main() {
    for sign in [1, -1] {
        run_count(sign);
        start_shapes(sign);
    }
    for (sign, r) in [(1, -1), (-1, 3), (-1, -1), (-1, 1)] {
        for order in [1, 2] {
            Root { sign, r }.check(order);
        }
    }
    small_delay();
    for sign in [-1, 1] {
        small_multiplier(sign);
    }
    ground(11, 0, 6);
    ground(13, 0, 7);
    ground(7, 1, 11);
}
