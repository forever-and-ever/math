import MatrixMortality.FuseLocal
import Mathlib.Tactic.IntervalCases

/-!
# A real bound on the residue-compatible gaps

At a trial gap k a misreading can leave y+64i instead of y.
The next gap must then pay for that change, both in size and residue.
-/

namespace MatrixMortality.Fuse

variable {r : Source} {x y : ℚ} {i d : ℤ} {k j : ℕ} {w z : List ℕ}

/-- The two first gaps of a reading, using a residue at a terminal tail. -/
structure Bill (y : ℚ) (d i : ℤ) (j : ℕ) : Prop where
  lo : 0 < y+64*i
  hi : y+64*i < 331
  due : (64 : ℤ) ∣ d-105*i-j
  cap : (41+64*j)*(y+64*i) < 13545

private theorem receipt (hv : value r w = y+64*i) (h : Seal y d) :
    ∃ j, Bill y d i j ∧
      (1 < y+64*i → ∃ z, w = j :: z ∧ fee (y+64*i) = j+value r z) := by
  have pos : 0 < y+64*i := hv ▸ (value_bound r w).1
  have hi : y+64*i < 331 := hv ▸ (value_bound r w).2
  by_cases e : y+64*i = r.point
  · let j := ((d-105*i)%64).toNat
    have lim : (j : ℚ) < 64 := by exact_mod_cast (show j < 64 by unfold j; omega)
    have le : y+64*i ≤ 1 := e ▸ r.hi
    have upper : 41+64*(j : ℚ) ≤ 41+64*64 := by linarith only [lim]
    exact ⟨j,⟨pos,hi,by unfold j; omega,
      by linarith only [mul_le_mul upper le pos.le (by norm_num : (0:ℚ) ≤ 41+64*64)]⟩,
      fun q => False.elim (q.not_ge le)⟩
  · obtain ⟨j,z,eq,rfl⟩ := charge hv e
    have pay := (div_eq_iff (mul_ne_zero (by norm_num) pos.ne')).mp
      (sub_eq_iff_eq_add.mp (show 13545/(64*(y+64*i))-41/64 = j+value r z from eq))
    have cap : (41+64*j)*(y+64*i) < 13545 := by
      linarith only [pay, mul_pos (value_bound r z).1 pos]
    exact ⟨j,⟨pos,hi,(h.shift i).demand eq (h.shift i).lane,cap⟩,fun _ => ⟨z,rfl,eq⟩⟩

/-- At a proposed first gap, every possible mistake shifts the next value by 64i. -/
theorem invoice_cons {l : ℕ} {u : List ℕ} (hv : value r (l :: u) = x) (e : fee x = k+y)
    (hd : Seal y d) :
    ∃ (i : ℤ) (j : ℕ),
      (k : ℤ) = l+64*i ∧ value r u = y+64*i ∧
      Bill y d i j ∧ (1 < y+64*i → ∃ z, u = j :: z ∧ fee (y+64*i) = j+value r z) := by
  have du := (digit ((hv ▸ (value_bound r (l :: u)).1 : 0 < x).ne')).mp hv
  have diff : (64 : ℤ) ∣ (k : ℤ)-l := by
    refine Local.multiple ?_
    convert Local.sub (value_lane r u) hd.lane using 1
    push_cast
    linear_combination (du - e) / 64
  obtain ⟨i,hi⟩ := diff
  have hq : (k : ℚ)-l = 64*i := by exact_mod_cast hi
  have eq : value r u = y+64*i := by linarith only [hq,e,du]
  obtain ⟨j,b,t⟩ := receipt eq hd
  exact ⟨i,j,by omega,eq,b,t⟩

theorem invoice (hv : value r w = x) (hx : x ≠ r.point) (e : fee x = k+y)
    (hd : Seal y d) :
    ∃ (i : ℤ) (l j : ℕ) (u : List ℕ), w = l :: u ∧
      (k : ℤ) = l+64*i ∧ value r u = y+64*i ∧
      Bill y d i j ∧ (1 < y+64*i → ∃ z, u = j :: z ∧ fee (y+64*i) = j+value r z) := by
  obtain ⟨l,u,_,hu⟩ := charge hv hx
  obtain ⟨i,j,p,q,b,t⟩ := invoice_cons (hu ▸ hv : value r (l :: u) = x) e hd
  exact ⟨i,l,j,u,hu,p,q,b,t⟩

namespace Bill

private theorem bound (h : Bill y d i j) {a : ℚ} {m : ℕ} (ha : 0 < a)
    (hm : 13545 ≤ (41+64*(m : ℚ))*a) (hx : a ≤ y+64*i) : j < m := by
  by_contra! e
  have hi : (m : ℚ) ≤ j := by exact_mod_cast e
  have le : (41+64*(m : ℚ))*a ≤ (41+64*j)*(y+64*i) :=
    mul_le_mul (by linarith only [hi]) hx ha.le (by positivity)
  exact h.cap.not_ge (hm.trans le)

private theorem range (h : Bill y d i j) {l r : ℤ}
    (hl : y+64*(l-1) ≤ 0) (hr : 331 ≤ y+64*(r+1)) : l ≤ i ∧ i ≤ r := by
  constructor
  · by_contra! e
    have q : (i : ℚ) ≤ l-1 := by exact_mod_cast (show i ≤ l-1 by omega)
    linarith only [q,h.lo,hl]
  · by_contra! e
    have q : (r : ℚ)+1 ≤ i := by exact_mod_cast (show r+1 ≤ i by omega)
    linarith only [q,h.hi,hr]

private theorem cap_at (h : Bill y d i j) (l : ℤ) (m : ℕ) (a : ℚ)
    (ha : 0 < a) (hm : 13545 ≤ (41+64*(m : ℚ))*a) (hx : a ≤ y+64*l) :
    l ≤ i → j < m := by
  intro e
  have q : (l : ℚ) ≤ i := by exact_mod_cast e
  exact h.bound ha hm (by linarith only [q,hx])

/-- The two live phases of the clock. -/
theorem clock (h : Bill y d i j) (lo : 9/10 ≤ y) (hi : y ≤ 11/10)
    (hd : d = 210 ∨ d = 211) (top : i ≤ 3) : i = 0 ∨ (i = 2 ∧ j+210 = d) := by
  have bot := (h.range (l := 0) (r := 5) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])).1
  have one := h.cap_at 1 3 64 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have two := h.cap_at 2 2 128 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  omega

/-- A first digit 211 cannot be replaced by 147, 83 or 19. -/
theorem pulse (h : Bill y d i j) (lo : 0 < y) (hi : y < 1)
    (hd : 4 ∣ d) (top : i ≤ 3) : i = 0 := by
  have bot := (h.range (l := 0) (r := 5) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])).1
  have one := h.cap_at 1 3 64 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have two := h.cap_at 2 2 128 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have three := h.cap_at 3 1 192 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  interval_cases i <;> omega

/-- The permitted exit must be followed by digit 4. -/
theorem exit (h : Bill y 4 i j) (lo : 36 < y) (hi : y < 39) : i = 0 ∧ j = 4 := by
  have rng := h.range (l := 0) (r := 4) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have bound := h.bound (m := 6) (a := 36) (by norm_num) (by norm_num)
    (by have hp : (0 : ℚ) ≤ i := by exact_mod_cast rng.1
        linarith only [hp,lo])
  have := h.due
  obtain ⟨lower,upper⟩ := rng
  interval_cases i <;> omega

/-- Taking the long gap one tick early fails even when the count is permitted. -/
theorem early (h : Bill y 22 i j) (lo : -44 < y) (hi : y < -10) : False := by
  have rng := h.range (l := 1) (r := 5) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have one := h.cap_at 1 10 20 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have two := h.cap_at 2 2 84 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  obtain ⟨lower,upper⟩ := rng
  interval_cases i <;> omega

/-- A prohibited count, at the ordinary exit. -/
theorem shut (h : Bill y (-3464) i j) (lo : 110 < y) (hi : y < 114) : False := by
  have rng := h.range (l := -1) (r := 3) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have bound := h.cap_at (-1) 4 46 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  obtain ⟨lower,upper⟩ := rng
  interval_cases i <;> omega

/-- A prohibited count, at the early exit. -/
theorem premature (h : Bill y (-3446) i j) (lo : 31 < y) (hi : y < 64) : False := by
  have rng := h.range (l := 0) (r := 4) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have bound := h.cap_at 0 7 31 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have one := h.cap_at 1 2 95 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  obtain ⟨lower,upper⟩ := rng
  interval_cases i <;> omega

/-- At an isolated live count, the two possible first digits of
the continuation both leave an impossible second digit. -/
theorem stopped (h : Bill y 51 i j) (lo : 209 < y) (hi : y < 226) : False := by
  obtain ⟨bot,top⟩ := h.range (l := -3) (r := 1) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have bound := h.cap_at (-3) 13 17 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have two := h.cap_at (-2) 3 81 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  interval_cases i <;> omega

theorem stopped_single (h : Bill y d i j) (lo : 163 < y) (hi : y < 180)
    (hd : d = 37 ∨ d = 19) : False := by
  obtain ⟨bot,top⟩ := h.range (l := -2) (r := 2) (by push_cast; linarith only [hi])
    (by push_cast; linarith only [lo])
  have bound := h.cap_at (-2) 6 35 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have one := h.cap_at 1 1 227 (by norm_num) (by norm_num) (by push_cast; linarith only [lo])
  have := h.due
  interval_cases i <;> omega

end Bill

end MatrixMortality.Fuse
