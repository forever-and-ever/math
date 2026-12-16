import MatrixMortality.ReturnPivot

/-!
# The discrepancy at a requested gate

Appending one transparent letter at a time exposes the exact power
of the radix multiplying the discrepancy from the pole. The same
prefix is evaluated independently in the coefficient table.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Constant part of the transparent prefix. -/
def fixed {q : ℚ} (g : Dial q) : List ℤ → ℚ
  | [] => 0
  | k::w => fixed g w + q^w.length*g.v^(k-w.length)

/-- Its coefficient list. -/
def fixedRow : List ℤ → Jet
  | [] => fun _ => 0
  | k::w => fun i => fixedRow w i + delay w.length (power (k-w.length)) i

/-- Size of exponents in the particular exceptional prefixes. -/
def narrow : List ℤ → Prop
  | [] => True
  | k::w => (k-w.length).natAbs ≤ 8 ∧ narrow w

/-- Requested position for the parameter at its pole. -/
def ask {q : ℚ} (g : Dial q) (w : List ℤ) (e : ℤ) :=
  spell g w (g.v^e*g.device.jump (crest g))

/-- Weight of the inverse distance after the delay has been removed. -/
def lever {q : ℚ} (g : Dial q) (e : ℤ) := g.v^(e-3)*weight g

/-- Discrepancy after removing the leading zeros. -/
def gap {q : ℚ} (g : Dial q) (e : ℤ) (z : ℚ) := lever g e*(1+g.device.delta-z)

/-- Unfolded gate at the pole. -/
def askRow (w : List ℤ) (e : ℤ) : Jet := fun i =>
  fixedRow w i + delay w.length (fun j => power e j + delay 1 (power (e-2)) j +
    delay 2 (blend (power (e-3)) crestRow) j) i

variable {q x z : ℚ} {s : Place q} {g : Dial q} {T D : ℕ} {w : List ℤ} {e : ℤ}

theorem spell_eq (g : Dial q) (w : List ℤ) (x : ℚ) :
    spell g w x = fixed g w + q^w.length*x := by
  induction w generalizing x with
  | nil => simp [fixed,spell]
  | cons k w ih => rw [spell,ih,fixed,List.length_cons,pow_succ]; ring

theorem jump_eq (f : g.Fit s) (e : ℤ) (z : ℚ) :
    g.v^e*g.device.jump z =
      g.v^e + q*g.v^(e-2) + q^2*(g.v^(e-3)*z) := by
  have v := f.vneg.ne
  rw [zpow_sub₀ v,zpow_sub₀ v]
  change g.v^e*(1+g.h+g.h^2*g.v*z) = _
  norm_num [Dial.h,Dial.u]
  field_simp

theorem ask_gap (f : g.Fit s)
    (eq : x = spell g w (g.v^e*g.device.jump (g.t+g.d*z))) :
    ask g w e - x = q^(w.length+8)*gap g e z := by
  rw [eq,ask,spell_eq,spell_eq,jump_eq f,jump_eq f,crest,gap,lever,weight_eq,pow_add]
  ring

namespace Glass

theorem onset (a : Glass g s T D) (h : narrow w) :
    Pane s (stock T D) (w.length+1) 37 (fixed g w) (fixedRow w) := by
  induction w with
  | nil => exact (Pane.start (Film.zero _) (Nat.zero_le _)).next (by decide)
  | cons k w ih =>
    have next := (a.power _ h.1).shift a.fit.small w.length (show 37 ≤ w.length+37 by omega)
    exact ((ih h.2).add next).next (by rw [List.length_cons]; omega)

theorem request (a : Glass g s T D) (h : narrow w) (le : w.length ≤ 16)
    (left : e.natAbs ≤ 8) (mid : (e-2).natAbs ≤ 8) (right : (e-3).natAbs ≤ 8) :
    Pane s (stock T D) 20 (w.length+21) (ask g w e) (askRow w e) := by
  have small := a.fit.small
  have first := (a.power e left).lower small (show 21 ≤ 37 by decide)
  have second := (a.power _ mid).shift small 1 (show 21 ≤ 1+37 by decide)
  rw [pow_one] at second
  have last := ((a.power _ right).lower small (show 19 ≤ 37 by decide)).mul
    a.crest_data small (by decide)
  have endAt := (first.add second).add (last.shift small 2 (show 21 ≤ 2+19 by decide))
  have term := endAt.shift small w.length (le_refl (w.length+21))
  have head := (a.onset h).lower small (show w.length+21 ≤ 37 by omega)
  rw [ask,spell_eq,jump_eq a.fit]
  exact (head.add term).next (by omega)

end Glass
end MatrixMortality.ReturnHinge
