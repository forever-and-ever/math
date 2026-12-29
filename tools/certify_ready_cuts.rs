//! Ready cuts at −2 and −3. See audits/ready-cuts.md.
//! Compile with integer overflow checks.

use std::collections::HashMap;

const BOTTOM: i128 = 1 << 26;
const UNIT: i128 = 100 << 28;

// Reciprocal coordinates in hundredths. Only the negative quadrant
// needs a staircase. The last step continues to infinity.
const EDGE: [i128; 17] = [
    240, 275, 316, 362, 416, 477, 547, 628, 720, 826, 948, 1087, 1247, 1431, 1641, 1883, 2160,
];

fn prices(u: i128, v: i128) -> [i128; 17] {
    match (u, v) {
        (7, 3 | 11) => [
            180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 800,
        ],
        (16, 3) => [
            300, 260, 210, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 800,
        ],
        (16, 11) => [
            180, 190, 230, 270, 320, 330, 370, 430, 450, 440, 430, 410, 390, 370, 360, 340, 800,
        ],
        (25, 3) => [
            380, 330, 270, 210, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 180, 800,
        ],
        (25, 11) => [
            180, 180, 180, 180, 180, 180, 200, 210, 230, 260, 290, 340, 350, 360, 370, 350, 800,
        ],
        _ => panic!("unprepared residues {u} {v}"),
    }
}

// Homogeneous coordinates x=a/z, y=b/z.
#[derive(Clone, Copy)]
struct Mark {
    a: i128,
    b: i128,
    z: i128,
}

impl Mark {
    fn step(self) -> usize {
        EDGE[1..].partition_point(|edge| edge * self.z.abs() <= 100 * self.b.abs())
    }

    fn covers(self, price: i128) -> bool {
        let (x, y) = match (
            self.a.signum() == self.z.signum(),
            self.b.signum() == self.z.signum(),
        ) {
            (true, true) => (75, 60),
            (true, false) => (100, 240),
            (false, true) => (200, 60),
            (false, false) => (price, 240),
        };
        x * self.z.abs() <= 100 * self.a.abs() && y * self.z.abs() <= 100 * self.b.abs()
    }
}

fn bottom() {
    // Only true upper bounds are needed. A column sends N to −2N−(−3)^Q.
    let limit = i64::try_from(4 * BOTTOM).unwrap();
    let index = |m: i64| usize::try_from(m.div_euclid(12) + limit / 12 + 1).unwrap();
    let mut width = vec![u8::MAX; index(limit) + 1];
    width[index(1)] = 2;
    for q in 1..=19 {
        let b = -(-3_i64).pow(q);
        let centre = b / 3;
        for gap in (4..=limit + centre.abs()).step_by(4) {
            for m in [centre - gap, centre + gap] {
                if m.abs() > limit || m.rem_euclid(12) != 1 {
                    continue;
                }
                let n = (b - m) / 2;
                if n.abs() <= limit && n.rem_euclid(12) == 1 {
                    if let Some(p) = width[index(n)].checked_add(1) {
                        width[index(m)] = width[index(m)].min(p);
                    }
                }
            }
        }
        let cap = i64::try_from(BOTTOM).unwrap().min(5 * b.abs() / 3);
        for k in -(cap + 1) / 12..=(cap - 1) / 12 {
            let m = 12 * k + 1;
            let v = (m * b.rem_euclid(16).pow(3)).rem_euclid(16);
            if v % 8 != 3 {
                continue;
            }
            assert_eq!((v * b - m) % 16, 0);
            let b = i128::from(b);
            let z = i128::from(m);
            if 5 * b.abs() > 108 * z.abs() {
                continue;
            }
            let mut a = 4_i128;
            for p in 2..width[index(m)] {
                if a.abs() > 64 * z.abs() {
                    break;
                }
                if 4 * a.abs() >= 3 * z.abs() && (z - 7 * a) % 9 == 0 {
                    let u = [7, 16, 25]
                        .into_iter()
                        .find(|u| (z - u * a) % 27 == 0)
                        .unwrap();
                    let point = Mark { a, b, z };
                    assert!(
                        !point.covers(prices(u, v.into())[point.step()]),
                        "M={m} P={p} Q={q}"
                    );
                }
                a *= -2;
            }
        }
    }
    assert!(5 * 3_i128.pow(20) > 108 * BOTTOM);
}

#[derive(Clone, Copy)]
struct Strip {
    scale: i128,
    divisor: i128,
    offset: i128,
}

impl Strip {
    fn scale(self, s: i128) -> Self {
        Self {
            scale: self.scale * s,
            offset: self.offset * s,
            ..self
        }
    }
    fn peel(self, t: i128) -> Self {
        Self {
            divisor: self.divisor * t,
            offset: self.offset + self.divisor,
            ..self
        }
    }
    fn residue(self, digit: Digits, modulus: i128) -> i128 {
        assert_eq!(digit.modulus % (modulus * self.divisor), 0);
        let r = self.scale * digit.value - self.offset;
        assert_eq!(r % self.divisor, 0);
        (r / self.divisor).rem_euclid(modulus)
    }
}

#[derive(Clone, Copy, Debug)]
struct Digits {
    value: i128,
    modulus: i128,
    depth: u32,
}

impl Digits {
    fn lifts(self, base: i128) -> impl Iterator<Item = Self> {
        (0..base).map(move |i| Self {
            value: self.value + i * self.modulus,
            modulus: base * self.modulus,
            depth: self.depth + 1,
        })
    }
}

struct Bank {
    s: i128,
    t: i128,
    modulus: i128,
    limit: i128,
    cuts: HashMap<(i128, i128), Vec<Strip>>,
}

impl Bank {
    fn build(&self, out: &mut Vec<Strip>, mut word: Strip, divisor: i128, mut u: i128) {
        while word.scale.abs() <= self.limit {
            if word.divisor == divisor {
                if (self.s == -2 && (u - 7) % 9 == 0) || (self.s == -3 && (u - 3) % 8 == 0) {
                    out.push(word);
                    return;
                }
            } else if (u - 1) % self.t == 0 {
                let v = (u - 1) / self.t;
                if (self.s == -2 && (v - 1) % 3 == 0) || (self.s == -3 && (v + 1) % 4 == 0) {
                    self.build(out, word.peel(self.t), divisor, v);
                }
            }
            word = word.scale(self.s);
            u *= self.s;
        }
    }

    fn get(&mut self, digits: Digits, n: u32) -> &[Strip] {
        let divisor = self.t.pow(n);
        let u = digits.value % (divisor.abs() * self.modulus);
        let key = (divisor, u);
        if !self.cuts.contains_key(&key) {
            let mut list = Vec::new();
            self.build(
                &mut list,
                Strip {
                    scale: 1,
                    divisor: 1,
                    offset: 0,
                },
                divisor,
                u,
            );
            list.sort_unstable_by_key(|c| (c.scale.abs(), c.offset));
            list.dedup_by_key(|c| (c.scale, c.offset));
            self.cuts.insert(key, list);
        }
        &self.cuts[&key]
    }
}

#[derive(Clone, Copy, Debug)]
struct Span(i128, i128);

impl Span {
    fn centre(self) -> i128 {
        assert_eq!((self.0 + self.1) % 2, 0);
        (self.0 + self.1) / 2
    }
    fn halves(self) -> [Self; 2] {
        [Self(self.0, self.centre()), Self(self.centre(), self.1)]
    }
}

#[derive(Clone, Copy, Debug)]
struct Tile {
    x: Span,
    y: Span,
    u: Digits,
    v: Digits,
}

impl Tile {
    fn child(self, row: Strip, col: Strip) -> [Mark; 4] {
        let at = |x, y| Mark {
            a: x * col.scale * row.divisor,
            b: y * row.scale * col.divisor,
            z: UNIT * row.scale * col.scale
                - x * row.offset * col.scale
                - y * col.offset * row.scale,
        };
        [
            at(self.x.0, self.y.0),
            at(self.x.0, self.y.1),
            at(self.x.1, self.y.0),
            at(self.x.1, self.y.1),
        ]
    }

    fn certifies(self, row: Strip, col: Strip) -> bool {
        assert!(row.divisor != 1 || col.divisor != 1);
        assert!(16 * UNIT * (row.scale * col.divisor).abs() <= BOTTOM * self.x.0.abs());
        assert!(27 * UNIT * (col.scale * row.divisor).abs() <= BOTTOM * self.y.0.abs());
        let fees = prices(row.residue(self.u, 27), col.residue(self.v, 16));
        let corners = self.child(row, col);
        // Bound every staircase step met by the image. A change of
        // denominator sign can take the reciprocal through infinity.
        let mut lo = 16;
        let mut hi = 0;
        for c in corners {
            if c.b.signum() == -c.z.signum() {
                lo = lo.min(c.step());
                hi = hi.max(c.step());
            } else {
                hi = 16;
            }
        }
        let price = *fees[lo..=hi].iter().max().unwrap();
        corners.iter().all(|c| c.covers(price))
    }

    fn check(self, rows: &mut Bank, cols: &mut Bank, depth: u32) -> usize {
        let Self { x, y, u, v } = self;
        let a = x.centre();
        let b = y.centre();
        let mut hit = false;
        for n in 1..=u.depth + v.depth {
            for j in n.saturating_sub(v.depth)..=n.min(u.depth) {
                let k = n - j;
                let columns = cols.get(v, k);
                for &row in rows.get(u, j) {
                    if 16 * UNIT * row.scale.abs() * 2_i128.pow(k) > BOTTOM * x.0.abs() {
                        break;
                    }
                    for group in columns.chunk_by(|g, h| g.scale == h.scale) {
                        let col = group[0];
                        let left = a * col.scale * row.divisor;
                        let right = b * row.scale * col.divisor;
                        if 27 * UNIT * (col.scale * row.divisor).abs() > BOTTOM * y.0.abs() {
                            break;
                        }
                        // At the centre, 3|z| cannot exceed either bound.
                        let cap = (4 * left.abs()).min(5 * right.abs());
                        let z0 = col.scale * (UNIT * row.scale - a * row.offset);
                        let step = b * row.scale;
                        let pos = |c: &Strip| 3 * (step * c.offset - z0) * step.signum();
                        let cut = group.partition_point(|c| pos(c) < -cap);
                        for &candidate in &group[cut..] {
                            if pos(&candidate) > cap {
                                break;
                            }
                            let point = Mark {
                                a: left,
                                b: right,
                                z: z0 - step * candidate.offset,
                            };
                            let fee =
                                prices(row.residue(u, 27), candidate.residue(v, 16))[point.step()];
                            if !point.covers(fee) {
                                continue;
                            }
                            if self.certifies(row, candidate) {
                                return 1;
                            }
                            hit = true;
                        }
                    }
                }
            }
        }
        if !hit || depth >= 13 {
            if u.depth < 10 && (v.depth == 14 || 3 * u.depth <= 2 * v.depth) {
                return u
                    .lifts(3)
                    .map(|u| Self { u, ..self }.check(rows, cols, depth))
                    .sum();
            }
            if v.depth < 14 {
                return v
                    .lifts(2)
                    .map(|v| Self { v, ..self }.check(rows, cols, depth))
                    .sum();
            }
        }
        assert!(hit && depth < 26, "uncovered {self:?}");
        let halves = if x.1.abs() * y.0.abs() > y.1.abs() * x.0.abs() {
            x.halves().map(|x| Self { x, ..self })
        } else {
            y.halves().map(|y| Self { y, ..self })
        };
        halves
            .into_iter()
            .map(|z| z.check(rows, cols, depth + 1))
            .sum()
    }
}

fn main() {
    bottom();
    let mut rows = Bank {
        s: -2,
        t: -3,
        modulus: 27,
        limit: 1 << 26,
        cuts: HashMap::new(),
    };
    let mut cols = Bank {
        s: -3,
        t: -2,
        modulus: 16,
        limit: 3_i128.pow(17),
        cuts: HashMap::new(),
    };
    let mut leaves = 0;
    let span = |a, b| Span(a * (UNIT / 100), b * (UNIT / 100));
    for u in [7, 16, 25] {
        for v in [3, 11] {
            let mut cover = |x, y| {
                let tile = Tile {
                    x,
                    y,
                    u: Digits {
                        value: u,
                        modulus: 27,
                        depth: 0,
                    },
                    v: Digits {
                        value: v,
                        modulus: 16,
                        depth: 0,
                    },
                };
                leaves += tile.check(&mut rows, &mut cols, 0);
            };
            cover(span(75, 1600), span(60, 540));
            cover(span(-200, -600), span(60, 540));
            cover(span(100, 6400), span(-240, -2160));
            for (pair, cost) in EDGE.windows(2).zip(prices(u, v)) {
                cover(span(-cost, -800), span(-pair[0], -pair[1]));
            }
        }
    }
    println!("|M| <= {BOTTOM}; {leaves} tiles");
}
