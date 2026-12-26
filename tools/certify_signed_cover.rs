//! Two-ended cuts for negative halving. See audits/signed-cover.md.
//! Compile with integer overflow checks.

const BOTTOM: i128 = 1 << 20;
const UNIT: i128 = 9 << 30;

fn bottom() {
    // At height Q store the least known width bound P for M, indexed by M+limit.
    let limit = 3_i32.pow(14);
    let index = |m: i32| usize::try_from(m + limit).unwrap();
    let mut width = vec![u8::MAX; index(limit) + 1];
    width[index(1)] = 1;
    for q in 1..=14 {
        let power = 3_i32.pow(q);
        // Removing a column sends M to (3^Q-M)/2, nearer the fixed point.
        let centre = power / 3;
        for distance in 1..=limit + centre {
            for m in [centre - distance, centre + distance] {
                if m > limit || m.rem_euclid(6) != 1 {
                    continue;
                }
                let child = (power - m) / 2;
                if let Some(p) = width[index(child)].checked_add(1) {
                    width[index(m)] = width[index(m)].min(p);
                }
            }
        }
        let end = i32::try_from(BOTTOM).unwrap().min(9 * power / 40);
        for m in (1..=end).step_by(6) {
            let mut p = 2;
            while 3 << p < 4 * m {
                p += 2;
            }
            assert!(width[index(m)] <= p, "M={m}, P={p}, Q={q}");
        }
    }
    assert!(40 * BOTTOM <= 9 * i128::from(limit));
}

#[derive(Clone, Copy)]
struct Strip {
    scale: i128,
    divisor: i128,
    offset: i128,
}

impl Strip {
    const EMPTY: Self = Self {
        scale: 1,
        divisor: 1,
        offset: 0,
    };

    fn tighten(self, factor: i128) -> Self {
        Self {
            scale: self.scale * factor,
            offset: self.offset * factor,
            ..self
        }
    }

    fn peel(self, base: i128) -> Self {
        Self {
            divisor: self.divisor * base,
            offset: self.offset + self.divisor,
            ..self
        }
    }

    // Which lift of 1 modulo |base| leaves a quotient equal to 1 modulo |base|?
    fn accepts(self, u: i128, base: i128) -> bool {
        (self.scale * u - self.offset - self.divisor) % (base * self.divisor) == 0
    }

    fn residue(self, base: i128) -> usize {
        let mut u = 1;
        let mut step = base;
        while step <= self.divisor.abs() {
            while (self.scale * u - self.offset - self.divisor) % (step * base) != 0 {
                u += step;
            }
            step *= base;
        }
        assert!(self.accepts(u, base));
        usize::try_from((u - 1) / base).unwrap()
    }
}

struct Strips {
    radix: usize,
    levels: Vec<Vec<Vec<Strip>>>,
}

impl Strips {
    fn new(scale: i128, divisor: i128, depth: u32, limit: i128) -> Self {
        let radix = usize::try_from(divisor.abs()).unwrap();
        let mut levels = vec![vec![vec![Strip::EMPTY]]];
        for i in 1..=depth {
            let mut level = vec![Vec::new(); radix.pow(i)];
            for strip in levels.last().unwrap().iter().flatten() {
                let mut cut = *strip;
                while cut.scale.abs() <= limit {
                    let next = cut.peel(divisor);
                    level[next.residue(divisor.abs())].push(next);
                    cut = cut.tighten(scale);
                }
            }
            levels.push(level);
        }
        Self { radix, levels }
    }

    fn choices(&self, digits: Digits) -> impl Iterator<Item = Strip> + '_ {
        self.levels[..=digits.depth]
            .iter()
            .flat_map(move |level| level[digits.value % level.len()].iter().copied())
    }
}

#[derive(Clone, Copy, Default)]
struct Digits {
    value: usize,
    depth: usize,
}

impl Digits {
    fn lifts(self, bank: &Strips) -> impl Iterator<Item = Self> + '_ {
        let step = bank.levels[self.depth].len();
        (0..bank.radix).map(move |i| Self {
            value: self.value + i * step,
            depth: self.depth + 1,
        })
    }
}

#[derive(Clone, Copy)]
struct Span(i128, i128);

impl Span {
    fn centre(self) -> i128 {
        assert_eq!((self.0 + self.1) % 2, 0);
        (self.0 + self.1) / 2
    }

    fn split(self) -> [Self; 2] {
        [Self(self.0, self.centre()), Self(self.centre(), self.1)]
    }
}

#[derive(Clone, Copy)]
struct Tile {
    a: Span,
    b: Span,
    u: Digits,
    v: Digits,
}

impl Tile {
    fn check(self, rows: &Strips, columns: &Strips, depth: u32) -> usize {
        let Self { a, b, u, v } = self;
        let mut centre_hit = false;
        for strip in rows.choices(u) {
            for col in columns.choices(v) {
                if strip.divisor == 1 && col.divisor == 1 {
                    continue;
                }
                // Leave an even first exponent.
                let row = if strip.scale * col.divisor < 0 {
                    strip.tighten(-2)
                } else {
                    strip
                };
                let r = row.scale * col.divisor;
                let t = col.scale * row.divisor;
                if UNIT * r > BOTTOM * a.0 || UNIT * t > BOTTOM * b.0 {
                    continue;
                }
                let holds = |x, y| {
                    let z = row.scale * col.scale * UNIT
                        - row.offset * col.scale * x
                        - col.offset * row.scale * y;
                    0 <= z && 4 * z <= 3 * x * t && 40 * z <= 9 * y * r
                };
                if !holds(a.centre(), b.centre()) {
                    continue;
                }
                centre_hit = true;
                if holds(a.0, b.0) && holds(a.0, b.1) && holds(a.1, b.0) && holds(a.1, b.1) {
                    assert!(row.accepts(1 + 3 * i128::try_from(u.value).unwrap(), 3));
                    assert!(col.accepts(1 + 2 * i128::try_from(v.value).unwrap(), 2));
                    return 1;
                }
            }
        }
        if !centre_hit || depth >= 12 {
            let more_columns = v.depth + 1 < columns.levels.len();
            if u.depth + 1 < rows.levels.len() && (!more_columns || 3 * u.depth <= 2 * v.depth) {
                return u
                    .lifts(rows)
                    .map(|u| Self { u, ..self }.check(rows, columns, depth))
                    .sum();
            }
            if more_columns {
                return v
                    .lifts(columns)
                    .map(|v| Self { v, ..self }.check(rows, columns, depth))
                    .sum();
            }
        }
        assert!(centre_hit && depth < 28, "uncovered tile");
        if a.1 * b.0 >= b.1 * a.0 {
            a.split()
                .map(|a| Self { a, ..self }.check(rows, columns, depth + 1))
                .into_iter()
                .sum()
        } else {
            b.split()
                .map(|b| Self { b, ..self }.check(rows, columns, depth + 1))
                .into_iter()
                .sum()
        }
    }
}

fn main() {
    bottom();
    let rows = Strips::new(-2, 3, 7, 8 * 3_i128.pow(7));
    let columns = Strips::new(3, -2, 9, 9 * 2_i128.pow(9));
    let root = Tile {
        a: Span(4 * UNIT / 3, 16 * UNIT / 3),
        b: Span(40 * UNIT / 9, 120 * UNIT / 9),
        u: Digits::default(),
        v: Digits::default(),
    };
    let leaves = root.check(&rows, &columns, 0);
    println!("M <= {BOTTOM}; {leaves} tiles");
}
