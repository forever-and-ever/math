import MatrixMortality.FuseGuard

/-! # The two exits of an exponential gap

A slot is a large run length plus a displacement. Multiplication by
16641 relocates the next run. The displacement selects the next gap,
or blocks both exits, independently of the affine bias.
-/

namespace MatrixMortality.Fuse

/-- The digit channel has a real bound and vanishes modulo 64. -/
structure Bias (s : ℚ) : Prop where
  lo : 0 ≤ s
  hi : s ≤ 1
  low : Local (s/64)

/-- One tick. -/
def single (s : ℚ) := 128/129 - 64*s/13545

/-- Two ticks and one move to the next slot. -/
def pair (s : ℚ) := 4096*s/11025

variable {s e y : ℚ} {d : ℤ}

theorem Bias.zero : Bias 0 := ⟨le_rfl, zero_le_one, ⟨0, 1, odd_one, by norm_num⟩⟩

theorem Bias.single (h : Bias s) : Bias (Fuse.single s) := by
  unfold Fuse.single
  refine ⟨by linarith only [h.hi], by linarith only [h.lo], ?_⟩
  have v := (Local.num 2).ratio (d := 129) (by decide)
  have u := ((Local.num 64).mul h.low).ratio (d := 13545) (by decide)
  convert v.sub u using 1
  push_cast
  ring

theorem Bias.pair (h : Bias s) : Bias (Fuse.pair s) := by
  unfold Fuse.pair
  refine ⟨by linarith only [h.lo], by linarith only [h.hi], ?_⟩
  convert ((Local.num 4096).mul h.low).ratio (d := 11025) (by decide) using 1
  push_cast
  ring

theorem Seal.adjust (h : Seal y d) {x : ℚ} (hx : Local ((x-y)/4096)) : Seal x d := by
  unfold Seal at h ⊢
  convert h.add ((Local.num 105).mul hx) using 1
  ring

/-- A live slot. -/
structure Armed (e : ℚ) : Prop where
  lo : -43 ≤ e
  hi : e ≤ -42
  low : Local ((e-3392)/4096)

/-- A dead slot. -/
structure Spent (e : ℚ) : Prop where
  lo : -1 ≤ e
  hi : e ≤ 1
  low : Local ((e-2080)/4096)

/-- Trial length of a run of additions and the offset left after it. -/
structure Slot where
  /-- Number of additions charged at a live exit. -/
  gap : ℕ
  tall : 10000 ≤ gap
  aligned : 4 ∣ gap
  /-- Rational displacement controlling both exits. -/
  shift : ℚ
  mode : Armed shift ∨ Spent shift

/-- End of the ordinary route, before paying the next digit. -/
def court (s e : ℚ) := (13545-64*s)/169 + e

/-- End of the route leaving the clocks one tick early. -/
def flank (s e : ℚ) := (105^2+4096*129*s)/(105*169) + e

private theorem court_adjust (h : Bias s) (b : ℚ) (he : Local ((e-b)/4096)) :
    Local ((court s e - (13545/169+b))/4096) := by
  convert he.sub (h.low.ratio (d := 169) (by decide)) using 1
  push_cast
  unfold court
  ring

private theorem flank_adjust (h : Bias s) (b : ℚ) (he : Local ((e-b)/4096)) :
    Local ((flank s e - (105/169+b))/4096) := by
  have v := ((Local.num 8256).mul h.low).ratio (d := 17745) (by decide)
  convert he.add v using 1
  push_cast
  unfold flank
  ring

theorem Armed.court (h : Armed e) (hs : Bias s) :
    Seal (Fuse.court s e) 4 ∧ 36 < Fuse.court s e ∧ Fuse.court s e < 39 := by
  have hd : Seal (13545/169+3392) 4 := ⟨14494, 169, by decide, by norm_num [Seal]⟩
  refine ⟨hd.adjust (court_adjust hs 3392 h.low), ?_⟩
  unfold Fuse.court
  constructor <;> linarith only [h.lo,h.hi,hs.lo,hs.hi]

theorem Armed.flank (h : Armed e) (hs : Bias s) :
    Seal (Fuse.flank s e) 22 ∧ -44 < Fuse.flank s e ∧ Fuse.flank s e < -10 := by
  have hd : Seal (105/169+3392) 22 := ⟨14197, 169, by decide, by norm_num [Seal]⟩
  refine ⟨hd.adjust (flank_adjust hs 3392 h.low), ?_⟩
  unfold Fuse.flank
  constructor <;> linarith only [h.lo,h.hi,hs.lo,hs.hi]

theorem Spent.court (h : Spent e) (hs : Bias s) :
    Seal (Fuse.court s e + 32) (-3464) ∧
      110 < Fuse.court s e + 32 ∧ Fuse.court s e + 32 < 114 := by
  have hd : Seal (13545/169+2112) (-3464) := ⟨-209, 169, by decide, by norm_num [Seal]⟩
  have e' : Local ((e+32-2112)/4096) := by convert h.low using 1; ring
  have eq : Fuse.court s e + 32 = Fuse.court s (e+32) := by unfold Fuse.court; ring
  rw [eq]
  refine ⟨hd.adjust (court_adjust hs 2112 e'), ?_⟩
  unfold Fuse.court
  constructor <;> linarith only [h.lo,h.hi,hs.lo,hs.hi]

theorem Spent.flank (h : Spent e) (hs : Bias s) :
    Seal (Fuse.flank s e + 32) (-3446) ∧
      31 < Fuse.flank s e + 32 ∧ Fuse.flank s e + 32 < 64 := by
  have hd : Seal (105/169+2112) (-3446) := ⟨-506, 169, by decide, by norm_num [Seal]⟩
  have e' : Local ((e+32-2112)/4096) := by convert h.low using 1; ring
  have eq : Fuse.flank s e + 32 = Fuse.flank s (e+32) := by unfold Fuse.flank; ring
  rw [eq]
  refine ⟨hd.adjust (flank_adjust hs 2112 e'), ?_⟩
  unfold Fuse.flank
  constructor <;> linarith only [h.lo,h.hi,hs.lo,hs.hi]

/-- The integral shift at a dead slot is absorbed into the trial length. -/
theorem Slot.lane (a : Slot) (hs : Bias s) :
    ∃ (k : ℕ) (y : ℚ), 4 ∣ k ∧ Lane y ∧ 36 < y ∧ y < 114 ∧
      (a.gap : ℚ)+court s a.shift = k+y := by
  rcases a.mode with h | h
  · obtain ⟨c,l,r⟩ := h.court hs
    exact ⟨a.gap, _, a.aligned, c.lane, l, by linarith only [r], rfl⟩
  · obtain ⟨c,l,r⟩ := h.court hs
    have := a.aligned
    have ht := a.tall
    refine ⟨a.gap-32, _, by omega, c.lane, by linarith only [l], r, ?_⟩
    rw [Nat.cast_sub (by omega : 32 ≤ a.gap)]
    push_cast
    ring

end MatrixMortality.Fuse
