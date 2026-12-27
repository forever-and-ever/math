import MatrixMortality.ClockBounds
import MatrixMortality.ClockPlace

/-!
# No premature exits

In matrix order a run of two bits forces a complete block. Distinct
bits can occur at the head only on the last tick.
-/

namespace MatrixMortality.Crossed

open Place

/-- Register biases accepted by both observers. -/
structure Admissible (t : ℚ) : Prop where
  range : 0 ≤ t ∧ t ≤ 1
  east : Place.east.Fits t
  west : Place.west.Fits (1-t)

/-- A finite address, its two depths and a candidate word. -/
structure Demand (t : ℚ) (b : Bool) (n u v : ℕ) (w : List Bool) : Prop where
  bias : Admissible t
  sum : u+v = 3*n
  hit : Reads rate w (t+polarity b*span rate^n/rate^u)

variable {t : ℚ} {b : Bool} {n u v : ℕ} {w : List Bool}

theorem Admissible.zero : Admissible 0 :=
  ⟨⟨le_rfl,zero_le_one⟩,Place.east.fits_zero,by simpa using Place.west.fits_one⟩

theorem Admissible.one : Admissible 1 :=
  ⟨⟨zero_le_one,le_rfl⟩,Place.east.fits_one,by simpa using Place.west.fits_zero⟩

theorem Admissible.ash (h : Admissible t) : Admissible (Crossed.ash t) := by
  refine ⟨?_,h.east.left,?_⟩
  · have ht := h.range
    norm_num [Crossed.ash, rate, span, tri]
    constructor <;> linarith
  · convert h.west.right using 1
    norm_num [Crossed.ash, Place.west, rate, span, tri]

theorem Admissible.birch (h : Admissible t) : Admissible (Crossed.birch t) := by
  refine ⟨?_,h.east.right,?_⟩
  · have ht := h.range
    norm_num [Crossed.birch, rate, span, tri]
    constructor <;> linarith
  · convert h.west.left using 1
    norm_num [Crossed.birch, Place.west, rate, span, tri]
    ring

private theorem reflect (b : Bool) (hu : u+v = 3*n) (t : ℚ) :
    1-(t+polarity b*span rate^n/rate^u) =
      (1-t)+polarity (!b)*span rate⁻¹^n/(rate⁻¹)^v := by
  have rev : span rate⁻¹ = span rate/rate^3 := by norm_num [span, tri, rate]
  have eq : rate^u*rate^v = (rate^3)^n := by rw [← pow_add, hu, pow_mul]
  rw [flip, rev, div_pow, inv_pow, ← eq]
  have hr := rate_pos
  field_simp
  ring

namespace Demand

theorem local_pair (h : Demand t b n u v w) :
    (∃ x : east.ring, (east.key ∣ x ∨ east.key^2 ∣ x-1) ∧ Signal east.key w b n u x) ∧
    (∃ y : west.ring, Signal west.key (dual w) (!b) n v y) := by
  have hw := h.hit.dual_view
  rw [reflect b h.sum] at hw
  obtain ⟨y,_,hy⟩ := west.signal h.bias.west hw
  exact ⟨east.signal h.bias.east h.hit, y, hy⟩

theorem positive (h : Demand t b n u v w) : 0 < u ∧ 0 < v ∧ 0 < n := by
  obtain ⟨⟨_,_,a⟩,⟨_,d⟩⟩ := h.local_pair
  have h₁ := a.pos east.sharp
  have h₂ := d.pos west.sharp
  have s := h.sum
  exact ⟨h₁,h₂,by omega⟩

theorem no_lone (h : Demand t b n u v [false]) : False := by
  obtain ⟨⟨_,_,a⟩,⟨_,d⟩⟩ := h.local_pair
  have h₁ := (a.low east.sharp (Jet.lone _)).1
  have h₂ := (d.high west.sharp (Jet.other _)).1
  have s := h.sum
  omega

theorem no_other (h : Demand t b n u v [true]) : False := by
  obtain ⟨⟨_,_,a⟩,⟨_,d⟩⟩ := h.local_pair
  have h₁ := (a.high east.sharp (Jet.other _)).1
  have h₂ := (d.low west.sharp (Jet.lone _)).1
  have s := h.sum
  omega

private theorem complete {R T : Type} [CommRing R] [CommRing T] [IsDomain R] [IsDomain T]
    {r x : R} {s y : T} {c : Bool} (f : Sharp r) (g : Sharp s)
    (a : Signal r (false :: false :: w) b n u x)
    (d : Signal s (true :: true :: dual w) c n v y)
    (sum : u+v = 3*n)
    (limit : 3 ≤ n → u = 3 → ∀ z, w ≠ false :: false :: false :: false :: false :: false :: z) :
    ∃ z, w = true :: z := by
  have pv := d.pos g
  match w with
  | true :: z => exact ⟨z,rfl⟩
  | [] =>
    obtain ⟨rfl,rfl⟩ := a.low f (Jet.pair _)
    by_cases h : v = 3
    · have hn : n = 2 := by omega
      subst n
      exact False.elim (a.bounce f (dvd_zero _))
    · have hi := d.first g
      exact False.elim (Jet.double_tip g ((pow_dvd_pow s (show 3 ≤ v-1 by omega)).trans hi.dvd))
  | false :: z =>
    obtain ⟨rfl,rfl⟩ := a.low f (Jet.triple _ z)
    have hi := (d.first g).dvd
    by_cases h : v = 3
    · have hn : n = 2 := by omega
      subst n
      obtain ⟨p,hp⟩ := Jet.fourth (w := dual z) g ((dvd_pow_self s (by omega)).trans hi)
      have hz : z = false :: dual p := by
        rw [← dual_dual z,hp]
        rfl
      subst z
      exact False.elim (a.bounce f (Jet.narrow _ _))
    · obtain ⟨p,hp⟩ := Jet.eight (w := dual z) g
        ((pow_dvd_pow s (show 3 ≤ v-1 by omega)).trans hi)
      exact False.elim (limit (by omega) rfl (dual p) (by rw [← dual_dual z,hp]; rfl))

theorem solid_left (h : Demand t b n u v (false :: false :: w)) :
    ∃ z, w = true :: z := by
  obtain ⟨⟨_,_,a⟩,⟨_,d⟩⟩ := h.local_pair
  refine complete east.sharp west.sharp a d h.sum ?_
  intro hn hu z hz
  subst w
  have e := h.hit.close h.bias.range hn (by omega)
  exact lt_asymm e.1 (eight_left z)

theorem solid_right (h : Demand t b n u v (true :: true :: w)) :
    ∃ z, w = false :: z := by
  obtain ⟨⟨x,_,a⟩,⟨_,d⟩⟩ := h.local_pair
  have a' : Signal east.key (true :: true :: dual (dual w)) b n u x := by
    rw [dual_dual]
    exact a
  obtain ⟨z,hz⟩ := complete (w := dual w) west.sharp east.sharp d a'
    ((Nat.add_comm v u).trans h.sum) (by
      intro hn hv z hz
      have hu : u+3 ≤ 3*n := by have hs := h.sum; omega
      have e := h.hit.close h.bias.range hn hu
      rw [← dual_dual w,hz] at e
      exact lt_asymm e.2 (eight_right (dual z)))
  exact ⟨dual z,by rw [← dual_dual w,hz]; rfl⟩

theorem finish_left (h : Demand t b n u v (false :: true :: w)) :
    n = 1 ∧ u = 2 ∧ v = 1 ∧ b = false := by
  obtain ⟨_,⟨_,d⟩⟩ := h.local_pair
  obtain ⟨hv,hb⟩ := d.high west.sharp (Jet.opposite _ (dual w))
  have hs := h.sum
  have hp := h.positive
  cases b
  · have hn : ¬ 2 ≤ n := fun hn => h.hit.left_change h.bias.range.1 hn (by omega)
    exact ⟨by omega, by omega, hv, rfl⟩
  · contradiction

theorem finish_right (h : Demand t b n u v (true :: false :: w)) :
    n = 1 ∧ u = 1 ∧ v = 2 ∧ b = true := by
  obtain ⟨⟨_,fit,a⟩,⟨_,d⟩⟩ := h.local_pair
  obtain ⟨rfl,rfl⟩ := a.high east.sharp (Jet.opposite _ w)
  have hs := h.sum
  obtain _ | k := n
  · omega
  match k with
  | 0 => exact ⟨rfl,rfl,by omega,rfl⟩
  | 1 =>
    obtain ⟨z,rfl⟩ := h.hit.two_pairs h.bias.range.2
    exact False.elim (a.second east.sharp fit)
  | 2 => exact False.elim (a.third east.sharp fit)
  | k+3 =>
    obtain ⟨z,rfl⟩ := h.hit.many_pairs h.bias.range (by omega)
    have swap (i : ℕ) : dual (Jet.volley false i z) = Jet.volley true i (dual z) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change true :: false :: dual (Jet.volley false i z) = _
        rw [ih]
        rfl
    have g : west.key^(3*(k+3)+2) ∣
        (Jet.scan west.key (dual (true :: false :: Jet.volley false (3*(k+3)+2) z))).e := by
      change _ ∣ (Jet.scan west.key (false :: true :: dual _)).e
      rw [swap]
      exact (pow_dvd_pow _ (Nat.le_succ _)).trans (Jet.plunge _ _ _)
    have bound := (d.first west.sharp).lower west.sharp g (west.sharp.sign _)
    omega

end Demand
end MatrixMortality.Crossed
