import Planar.RelayPacking

/-!
# What the programmed taps actually collect
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Which terms of the correction program use a given track. -/
abbrev Levy := (a : Packet) × (s : Packet.Track) × Fragment a s × Bool

namespace Grid

variable (x : Grid g target)

/-- Main-track contribution of all the signed translates of D. -/
def tax (u : Stripe) (i t : ℤ) :=
  ∑ e : Levy, x.unit (.inl e) u (some (barrel (.inl e))) i t

/-- One part of an impulse, ignoring the sign of the impulse itself. -/
def call (closing right second : Bool) (i t : ℤ) :=
  let v : Tap := .inr (closing,second,right)
  let r := warning closing
  x (some (barrel v)) (i-r.column second) (t-r.delay)

/-- The start and end impulses as read on the actual challenge. -/
def toll (b : Bool) (i t : ℤ) :=
  (x.call false b false i t - x.call false b true i t) -
    (x.call true b false i t - x.call true b true i t)

theorem main_signal (b : Bool) (i t : ℤ) :
    x.splash (.track (.signal b) .main) i t = x.tax (.signal b) i t := by
  rw [main,Fintype.sum_sum_type,tax]
  simp [unit,Tap.aim]

theorem main_challenge (b : Bool) (i t : ℤ) :
    x.splash (.track (.challenge b) .main) i t =
    x.tax (.challenge b) i t + x.toll b i t := by
  rw [main,Fintype.sum_sum_type,tax,add_right_inj]
  rw [Fintype.sum_prod_type]
  have columnSum (closing : Bool) :
      (∑ v : Bool × Bool, x.unit (.inr (closing,v)) (.challenge b)
        (some (barrel (.inr (closing,v)))) i t) =
      Tap.sign closing * (x.call closing b false i t - x.call closing b true i t) := by
    rw [Fintype.sum_prod_type]
    have side (k : Bool) :
        (∑ d, x.unit (.inr (closing,k,d)) (.challenge b)
          (some (barrel (.inr (closing,k,d)))) i t) =
        Tap.sign closing * Tap.sign k * x.call closing b k i t := by
      rw [Fintype.sum_eq_single b]
      · simp [call,unit,Tap.aim]
      · intro d ne
        simp [unit,Tap.aim,ne]
    rw [Fintype.sum_bool,side,side]
    simp only [Tap.sign,Bool.false_eq_true,if_false,if_true]
    ring
  rw [Fintype.sum_bool,columnSum,columnSum,toll]
  simp only [Tap.sign,Bool.false_eq_true,if_false,if_true]
  ring

variable {x} {p : Plan g target} {t : ℤ}

theorem tax_prior (past : x.Follows p t) (u : Stripe) (i : ℤ) :
    x.tax u i t = p.grid.tax u i t := by
  rw [tax,tax]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a,s,⟨k,d⟩,b⟩ _
  have pos := (Pace.shift_bounds a).1
  have first := Pace.order.1
  have prev := past (some (barrel (.inl ⟨a,s,⟨k,d⟩,b⟩)))
    (i-((a.correction s).get k).1) (t-Pace.shift a) (by omega)
  simp only [unit,Tap.aim,prev]

theorem Tied.exchange (tied : x.Tied t) (s w : Slot g target)
    (eq : s.1.driver = w.1.driver) (i : ℤ) :
    x (some s) i t = x (some w) i t := by
  by_cases col : 0 ≤ i ∧ i ≤ 6
  · have a := tied.link s col.1 col.2
    have b := tied.link w col.1 col.2
    rw [Grid.link,sub_eq_zero,eq] at a
    rw [Grid.link,sub_eq_zero] at b
    exact a.trans b.symm
  · rw [tied.safe.off (some s) _ _ col,tied.safe.off (some w) _ _ col]

theorem call_eq (past : x.Follows p t) (tied : x.Tied t) (c b k : Bool) (i : ℤ) :
    x.call c b k i t = x.half (warning c) k i t := by
  let r := warning c
  let s : Slot g target := barrel (.inr (c,k,b))
  let w : Slot g target := probe r k
  have eq : s.1.driver = w.1.driver := rfl
  change x (some s) (i-r.column k) (t-r.delay) = x (some w) (i-r.column k) (t-r.delay)
  have nonneg : 0 ≤ r.delay := by have := Pace.order; rw [Trigger.delay]; split <;> omega
  rcases nonneg.eq_or_lt with zero|pos
  · rw [← zero,sub_zero]
    exact tied.exchange s w eq _
  · rw [past _ _ _ (by omega),past _ _ _ (by omega),Plan.grid,Plan.grid,
      Plan.train,Plan.train,eq]

theorem toll_eq (past : x.Follows p t) (tied : x.Tied t) (b : Bool) (i : ℤ) :
    x.toll b i t = x.impulse .wake i t - x.impulse .close i t := by
  simp only [toll,call_eq past tied,warning,Bool.false_eq_true,if_false,if_true,impulse]

end Grid

end

end Planar.Relay
