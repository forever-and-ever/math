//! Finite dyadic checks for audits/echo-switch.md.
//! Compile with overflow checks. Only the low-bit registers wrap.

use std::collections::BTreeSet;

fn inverse(x: u64) -> u64 {
    let mut y = x;
    for _ in 0..5 {
        y = y.wrapping_mul(2_u64.wrapping_sub(x.wrapping_mul(y)));
    }
    assert_eq!(x.wrapping_mul(y), 1);
    y
}

/// The rising letter has offset 2^h. The falling letter fixes zero.
/// Work in the inverse chart when reading a descent from the bottom.
struct Climb {
    h: i32,
    rise: i32,
    fall: i32,
    up: u64,
    down: u64,
}

impl Climb {
    fn new(a: i32, u: i64, v: i64, descending: bool) -> Self {
        let h = a - 1;
        let (rise, fall, up, down) = if descending {
            (h, a, v, u)
        } else {
            (a, h, u, v)
        };
        Self {
            h,
            rise,
            fall,
            up: up.cast_unsigned(),
            down: inverse(down.cast_unsigned()),
        }
    }

    fn position(&self, i: i32, j: i32) -> i32 {
        self.rise * i - self.fall * j
    }

    fn deposit(&self, i: i32, j: i32) -> u64 {
        let shift = u32::try_from(self.position(i, j) + self.h).unwrap();
        self.up
            .wrapping_pow(i.cast_unsigned())
            .wrapping_mul(self.down.wrapping_pow(j.cast_unsigned()))
            .checked_shl(shift)
            .unwrap_or(0)
    }

    /// A one bit denotes the falling letter.
    fn offset(&self, word: u32) -> Option<u64> {
        let (mut i, mut j, mut value) = (0, 0, 0_u64);
        for bit in 0..17 {
            if word & (1 << bit) == 0 {
                value = value.wrapping_add(self.deposit(i, j));
                i += 1;
            } else {
                j += 1;
                if self.position(i, j) < -self.h {
                    return None;
                }
            }
        }
        Some(value)
    }

    /// Longest first. A shorter residue may not be a prefix of any
    /// previously selected residue, reading from the low end.
    fn code(&self, start: u32, sizes: &[usize]) {
        let mut chosen = Vec::new();
        for (w, &size) in (start..).zip(sizes) {
            let m = self.position(17 - w.cast_signed(), w.cast_signed());
            assert!((1..64).contains(&m));
            let mask = (1_u64 << m) - 1;
            let banned: BTreeSet<u64> = chosen.iter().map(|&x| x & mask).collect();
            let words: BTreeSet<_> = (0_u32..1 << 17)
                .filter(|word| word.count_ones() == w)
                .filter_map(|word| self.offset(word))
                .map(|x| x & mask)
                .filter(|x| !banned.contains(x))
                .collect();
            assert!(words.len() >= size, "w={w} found {}", words.len());
            chosen.extend(words);
        }
    }

    /// At (i,j), row[j] still holds (i-1,j). Adding a rise rotates
    /// that array; adding a fall copies (i,j-1) with no change.
    fn all_bits(&self, bits: usize) {
        let width = 1 << bits;
        let falls = bits - 6;
        let mut row = vec![vec![0_u8; width]; falls + 1];
        row[0][0] = 1;
        for i in 0..=i32::try_from(falls + 2).unwrap() {
            for j in 0..=falls {
                let (left, right) = row.split_at_mut(j);
                let cell = &mut right[0];
                let m = self.position(i, i32::try_from(j).unwrap());
                if m < -self.h {
                    cell.fill(0);
                    continue;
                }
                if i > 0 && m - self.rise >= -self.h {
                    let d = self.deposit(i - 1, i32::try_from(j).unwrap());
                    cell.rotate_right(usize::try_from(d % (1 << bits)).unwrap());
                }
                if let Some(prev) = left.last() {
                    for (x, y) in cell.iter_mut().zip(prev) {
                        *x |= y;
                    }
                }
            }
        }
        assert!(row[falls].iter().all(|&bit| bit == 1));
    }
}

fn main() {
    for x in [1, -1] {
        for y in [1, -1] {
            for s in 1..=6 {
                let t = 3_i64.pow(s);
                Climb::new(3, x * t, y * 3 * t, false).all_bits(if s == 1 { 21 } else { 22 });
            }
            Climb::new(4, 3 * x, 9 * y, false).code(3, &[543, 1684, 3686, 5616]);
            Climb::new(4, 3 * x, 9 * y, true).code(2, &[90, 349, 849]);
            Climb::new(5, x, 3 * y, false).code(3, &[646, 1684, 3689, 5626, 5411]);
            Climb::new(5, x, 3 * y, true).code(2, &[90, 349, 896, 1431]);
            println!("signs {x:+} {y:+}: dyadic covers and four 17-letter codes");
        }
    }
}
