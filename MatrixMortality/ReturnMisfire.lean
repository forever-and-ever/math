import MatrixMortality.ReturnRequest

/-!
# The three off-center discrepancies

Only the first three digits can enter these windows. The last one
appears linearly, seven places into the short discrepancy and at the
very start of the long discrepancy.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Five resets before the gate. -/
def early : List ℤ := [0,0,0,0,0]

/-- Twelve resets before the gate. -/
def late : List ℤ := [10,10,10,10,7,3,2,2,2,2,2,2]

/-- A single nonzero coefficient. -/
def spike (j : ℕ) (d : ℤ) : Jet := fun i => if i = j then d else 0

/-- Discrepancy at the short gate with second digit zero. -/
def earlyRow (d : ℤ) : Jet := fun i =>
  row [2,-2,2,-2,2,-2,2,-4,13,-9,-1,-1,3] i + spike 7 (2*d) i

/-- Discrepancy at the long gate. -/
def lateRow (d : ℤ) : Jet := fun i => row [-2,0,10,2] i + spike 0 (2*d) i

private theorem early_check : ∀ i : Fin 26,
    askRow early (-5) i - paint 6 origin [1,0] i = delay 13 (earlyRow 0) i := by
  decide +kernel

private theorem negative_check : ∀ i : Fin 16,
    askRow early (-5) i - paint 6 origin [1,-1] i = delay 13 (row [0,-2,2]) i := by
  decide +kernel

private theorem late_check : ∀ i : Fin 24,
    askRow late (-2) i - paint 6 origin [1,-1] i = delay 20 (lateRow 0) i := by
  decide +kernel

private theorem third_digit (a b d : ℤ) (rest : List ℤ) {j : ℕ} (l : j < 26) :
    paint 6 origin (a::b::d::rest) j =
      paint 6 origin [a,b] j-spike 20 (2*d) j := by
  rw [paint,paint,paint,paint_early _ _ (by omega : j < 6+7+7+7)]
  rw [paint,paint,paint]
  by_cases h : 20 ≤ j
  · have c : j-20 ≤ 5 := by omega
    have val : power (-5) (j-20)-power (-4) (j-20) = if j=20 then -2 else 0 := by
      interval_cases j <;> decide
    rw [digit,show 6+7+7=20 by decide,if_pos h,val,spike]
    split <;> ring
  · simp [digit,h,spike,show j ≠ 20 by omega]

private theorem early_shift (d : ℤ) (i : Fin 26) :
    delay 13 (earlyRow 0) i + spike 20 (2*d) i = delay 13 (earlyRow d) i := by
  simp only [delay,earlyRow,spike,mul_zero,ite_self,add_zero]
  split_ifs <;> first | rfl | omega

private theorem late_shift (d : ℤ) (i : Fin 24) :
    delay 20 (lateRow 0) i + spike 20 (2*d) i = delay 20 (lateRow d) i := by
  simp only [delay,lateRow,spike,mul_zero,ite_self,add_zero]
  split_ifs <;> first | rfl | omega

variable {q x z : ℚ} {s : Place q} {g : Dial q} {T D : ℕ} {d : ℤ} {ds : List ℤ}

theorem Pane.trim {B h n m : ℕ} {p : Jet} (a : Pane s B h (m+n) (q^m*x) (delay m p))
    (nz : q ≠ 0) : Pane s B h n x p := by
  have tail := a.remove nz (fun j => by simp [delay,not_le.mpr j.isLt])
  exact tail.change (fun i => by simp [delay])

namespace Glass

theorem early_gap (a : Glass g s T D) (b : Bounded s D (1::0::d::ds) x)
    (len : ds.length = 2)
    (eq : g.data (pack q (1::0::d::ds) x) =
      spell g early (g.v^(-5:ℤ)*g.device.jump (g.t+g.d*z))) :
    Pane s (stock T D) 22 13 (gap g (-5) z) (earlyRow d) := by
  have base := a.data b (by simp [len])
  have val := a.request (w := early) (e := -5) (by simp only [early,narrow]; decide)
    (by decide) (by decide) (by decide) (by decide)
  have sub := (val.lower a.fit.small (show 26 ≤ early.length+21 by decide)).sub
    (base.lower a.fit.small (by decide))
  rw [ask_gap a.fit eq] at sub
  refine Pane.trim (m := 13) (p := earlyRow d) ?_ a.fit.sign.ne
  refine (sub.next (k := 22) (by decide)).change ?_
  intro i
  rw [third_digit _ _ _ _ i.isLt,← sub_add,early_check i,early_shift d i]

theorem negative_gap (a : Glass g s T D) (b : Bounded s D (1::(-1)::ds) x)
    (len : ds.length = 3)
    (eq : g.data (pack q (1::(-1)::ds) x) =
      spell g early (g.v^(-5:ℤ)*g.device.jump (g.t+g.d*z))) :
    Pane s (stock T D) 22 3 (gap g (-5) z) (row [0,-2,2]) := by
  have base := a.data b (by simp [len])
  have val := a.request (w := early) (e := -5) (by simp only [early,narrow]; decide)
    (by decide) (by decide) (by decide) (by decide)
  have sub := (val.lower a.fit.small (show 16 ≤ early.length+21 by decide)).sub
    (base.lower a.fit.small (by decide))
  rw [ask_gap a.fit eq] at sub
  refine Pane.trim (m := 13) (p := row [0,-2,2]) ?_ a.fit.sign.ne
  refine (sub.next (k := 22) (by decide)).change ?_
  intro i
  have same : paint 6 origin (1::(-1)::ds) i = paint 6 origin [1,-1] i := by
    rw [paint,paint,paint_early _ _ (by omega : i.val < 6+7+7)]
    rfl
  rw [same]
  exact negative_check i

theorem late_gap (a : Glass g s T D) (b : Bounded s D (1::(-1)::d::ds) x)
    (len : ds.length = 2)
    (eq : g.data (pack q (1::(-1)::d::ds) x) =
      spell g late (g.v^(-2:ℤ)*g.device.jump (g.t+g.d*z))) :
    Pane s (stock T D) 22 4 (gap g (-2) z) (lateRow d) := by
  have base := a.data b (by simp [len])
  have val := a.request (w := late) (e := -2) (by simp only [late,narrow]; decide)
    (by decide) (by decide) (by decide) (by decide)
  have sub := (val.lower a.fit.small (show 24 ≤ late.length+21 by decide)).sub
    (base.lower a.fit.small (by decide))
  rw [ask_gap a.fit eq] at sub
  refine Pane.trim (m := 20) (p := lateRow d) ?_ a.fit.sign.ne
  refine (sub.next (k := 22) (by decide)).change ?_
  intro i
  rw [third_digit _ _ _ _ (by omega : i.val < 26),← sub_add,late_check i,late_shift d i]

end Glass
end MatrixMortality.ReturnHinge
