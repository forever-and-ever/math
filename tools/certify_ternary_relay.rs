//! All-length ternary carry covers. See audits/ternary-relay.md.
//! Astra 6.3, elicited by @eternalism_4eva. Run with overflow checks.

use std::collections::BTreeMap;

const SIGNS: [i32; 2] = [1, -1];
const TRITS: [i32; 3] = [0, 1, 2];

fn trit(x: i32) -> usize {
    usize::try_from(x.rem_euclid(3)).unwrap()
}

fn bits(code: usize) -> [i32; 3] {
    [0, 1, 2].map(|i| SIGNS[code >> i & 1])
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Cell {
    height: i32,
    carry: i32,
    last: i32,
}

#[derive(Clone, Copy)]
struct Letter {
    previous: i32,
    sign: i32,
    digit: i32,
}

struct Family {
    radix: i32,
    unit: i32,
    beta: i32,
    scale: i32,
    toll: i32,
    floor: i32,
    prices: &'static [[i32; 3]],
}

impl Family {
    fn price(&self, front: [i32; 3], end: i32, digit: i32) -> i32 {
        let width = self.prices.len() / 2;
        let code = front
            .into_iter()
            .rev()
            .fold(0, |a, s| 2 * a + usize::from(s < 0));
        self.prices[width * usize::from(end < 0) + code % width][trit(digit)]
    }

    // Restricting the increments can only discard witnesses.
    fn moves(&self, x: Cell, l: Letter) -> impl Iterator<Item = (Cell, i32, i32)> + '_ {
        let flip = i32::from(l.previous != l.sign);
        (-18..=2).filter_map(move |b: i32| {
            if b.rem_euclid(2) != flip {
                return None;
            }
            let height = x.height + b;
            let z = l.digit + x.carry + self.unit * l.sign * height;
            let last = (z + 1).rem_euclid(3) - 1;
            if last == 0 {
                return None;
            }
            let carry = (z - last) / self.radix;
            let gain = b + 2 * (flip - i32::from(x.last != last));
            Some((
                Cell {
                    height,
                    carry,
                    last,
                },
                b,
                gain,
            ))
        })
    }

    // Start with three trits. Only the first height enters the quadratic term.
    fn start(&self, p: i32, signs: [i32; 3], digits: [i32; 3]) -> Board {
        let letter = |i: usize| Letter {
            previous: if i == 0 { 1 } else { signs[i - 1] },
            sign: signs[i],
            digit: digits[i],
        };
        let before = self.price(signs, p, digits[0]);
        let origin = Cell {
            height: 0,
            carry: 0,
            last: p,
        };
        let mut bids = BTreeMap::new();
        for (x, h, g) in self.moves(origin, letter(0)) {
            let correction = signs[0] * (self.beta * h - self.unit.pow(2) * (h * (h - 1) / 2));
            for (y, _, j) in self.moves(x, letter(1)) {
                for (z, _, k) in self.moves(y, letter(2)) {
                    let front = [p * x.last, p * y.last, p * z.last];
                    let bid = TRITS.map(|a| {
                        SIGNS.map(|t| {
                            TRITS.map(|v| {
                                let trit =
                                    p * (v + correction + self.unit * (z.height + a) * x.last);
                                let after = self.price(front, p * t, trit);
                                g + j + k + (before + self.toll - after).div_euclid(self.scale)
                            })
                        })
                    });
                    offer(&mut bids, z, bid);
                }
            }
        }
        board(bids, self.floor)
    }

    fn advance(&self, rows: &Board, letter: Letter) -> Board {
        let mut bids = BTreeMap::new();
        for row in rows {
            for (y, b, gain) in self.moves(row.cell, letter) {
                if row.high + gain >= self.floor {
                    let bid = TRITS.map(|a| row.bid[trit(a + b)].map(|t| t.map(|v| v + gain)));
                    offer(&mut bids, y, bid);
                }
            }
        }
        board(bids, self.floor)
    }
}

// Remaining rise, terminal output sign, final carry including the high digit.
type Bid = [[[i32; 3]; 2]; 3];

fn offer(bids: &mut BTreeMap<Cell, Bid>, cell: Cell, bid: Bid) {
    bids.entry(cell)
        .and_modify(|old| {
            for (slot, value) in old
                .iter_mut()
                .flatten()
                .flatten()
                .zip(bid.into_iter().flatten().flatten())
            {
                *slot = (*slot).max(value);
            }
        })
        .or_insert(bid);
}

struct Row {
    cell: Cell,
    bid: Bid,
    high: i32,
    low: i32,
}

type Board = Vec<Row>;

fn board(bids: BTreeMap<Cell, Bid>, floor: i32) -> Board {
    let mut rows: Board = bids
        .into_iter()
        .filter_map(|(cell, bid)| {
            let slots = bid.iter().flatten().flatten();
            let high = *slots.clone().max().unwrap();
            let low = *slots.min().unwrap();
            (high >= floor).then_some(Row {
                cell,
                bid,
                high,
                low,
            })
        })
        .collect();
    rows.sort_by_key(|r| std::cmp::Reverse((r.high, r.low)));
    assert!(!rows.is_empty());
    rows
}

// One translation of height, carry and the final trit must serve every row.
fn covers(strong: &Board, weak: &Board) -> bool {
    let first = &weak[0];
    if weak.len() > strong.len() || strong[0].high < first.high {
        return false;
    }
    for anchor in strong.iter().take_while(|r| r.high >= first.high) {
        if anchor.cell.last != first.cell.last || anchor.low < first.low {
            continue;
        }
        let dh = anchor.cell.height - first.cell.height;
        let dc = anchor.cell.carry - first.cell.carry;
        let mut shifts = 0b111;
        for row in weak {
            let target = Cell {
                height: row.cell.height + dh,
                carry: row.cell.carry + dc,
                last: row.cell.last,
            };
            let Some(image) = strong
                .iter()
                .take_while(|r| r.high >= row.high)
                .find(|r| r.cell == target && r.low >= row.low)
            else {
                shifts = 0;
                break;
            };
            if image.low < row.high {
                for z in 0..3 {
                    if shifts & (1 << z) != 0
                        && row
                            .bid
                            .iter()
                            .flatten()
                            .zip(image.bid.iter().flatten())
                            .any(|(a, b)| (0..3).any(|i| a[i] > b[(i + z) % 3]))
                    {
                        shifts &= !(1 << z);
                    }
                }
                if shifts == 0 {
                    break;
                }
            }
        }
        if shifts != 0 {
            return true;
        }
    }
    false
}

type Layer = [Vec<Board>; 2];

fn insert(known: &Layer, next: &mut Layer, sign: i32, candidate: Board) {
    let i = usize::from(sign < 0);
    if known[i]
        .iter()
        .chain(&next[i])
        .any(|old| covers(&candidate, old))
    {
        return;
    }
    next[i].retain(|old| !covers(old, &candidate));
    next[i].push(candidate);
}

fn terminal(rows: &Board) -> bool {
    TRITS.into_iter().all(|e| {
        rows.iter()
            .any(|r| r.bid[0][usize::from(r.cell.last < 0)][trit(r.cell.carry + e)] >= 0)
    })
}

fn verify(family: &Family, p: i32) -> usize {
    let mut known = Layer::default();
    let mut next = Layer::default();
    // Auxiliary constant bids are subject to the same obligations as every root.
    for s in SIGNS {
        for last in SIGNS {
            let cell = Cell {
                height: 0,
                carry: 0,
                last,
            };
            let flat = Row {
                cell,
                bid: [[[3; 3]; 2]; 3],
                low: 3,
                high: 3,
            };
            insert(&known, &mut next, s, vec![flat]);
        }
    }
    for signs in (0..8).map(bits) {
        for i in TRITS {
            for j in TRITS {
                for k in TRITS {
                    insert(
                        &known,
                        &mut next,
                        signs[2],
                        family.start(p, signs, [i, j, k]),
                    );
                }
            }
        }
    }
    while next.iter().any(|layer| !layer.is_empty()) {
        let offset = known.each_ref().map(Vec::len);
        for i in 0..2 {
            known[i].append(&mut next[i]);
        }
        for (i, previous) in SIGNS.into_iter().enumerate() {
            for rows in &known[i][offset[i]..] {
                if previous == p {
                    assert!(terminal(rows));
                }
                for sign in SIGNS {
                    for digit in TRITS {
                        let child = family.advance(
                            rows,
                            Letter {
                                previous,
                                sign,
                                digit,
                            },
                        );
                        insert(&known, &mut next, sign, child);
                    }
                }
            }
        }
    }
    known.iter().map(Vec::len).sum()
}

fn main() {
    for family in [
        Family {
            radix: 3,
            unit: 4,
            beta: 0,
            scale: 2,
            toll: 1,
            floor: -5,
            prices: &[
                [3, 4, 0],
                [0, 3, 0],
                [0, 4, 0],
                [0, 3, 0],
                [1, 5, 1],
                [0, 2, 0],
                [0, 5, 1],
                [0, 2, 1],
            ],
        },
        Family {
            radix: 3,
            unit: -4,
            beta: 0,
            scale: 5,
            toll: 4,
            floor: -7,
            prices: &[
                [0, 0, 7],
                [0, 0, 0],
                [0, 0, 6],
                [0, 0, 0],
                [0, 0, 0],
                [0, 0, 0],
                [0, 0, 7],
                [0, 0, 0],
                [1, 0, 2],
                [0, 0, 2],
                [0, 0, 2],
                [0, 0, 0],
                [1, 0, 1],
                [0, 0, 1],
                [1, 0, 3],
                [0, 0, 2],
            ],
        },
        Family {
            radix: -3,
            unit: -2,
            beta: 0,
            scale: 5,
            toll: 4,
            floor: -5,
            prices: &[
                [8, 7, 0],
                [0, 6, 0],
                [0, 7, 0],
                [0, 6, 0],
                [2, 11, 1],
                [0, 2, 0],
                [0, 11, 1],
                [0, 2, 3],
            ],
        },
    ]
    .into_iter()
    .chain(TRITS.map(|beta| Family {
        radix: -3,
        unit: 2,
        beta,
        scale: 1,
        toll: 0,
        floor: -5,
        prices: &[[0, 0, 2], [0, 0, 0], [1, 0, 1], [0, 0, 1]],
    })) {
        let counts = SIGNS.map(|p| verify(&family, p));
        println!(
            "r={}, u={}, beta={}: {counts:?}",
            family.radix, family.unit, family.beta
        );
    }
}
