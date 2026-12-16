import Planar.RelayStrike

/-! # Positive words for lower triangular corrections -/

namespace Planar.Relay

variable {p : Base} {x y : Rat} {u v : List Bool}

/-- Rational with denominator dividing a power of the base. -/
def Local (p : Base) (x : Rat) := ∃ k : Nat, ∃ a : Int, p.q^k*x = a

theorem Local.add (h : Local p x) (l : Local p y) : Local p (x+y) := by
  obtain ⟨k, a, left⟩ := h
  obtain ⟨j, b, right⟩ := l
  refine ⟨k+j, (p.val : Int)^j*a + (p.val : Int)^k*b, ?_⟩
  rw [pow_add]
  push_cast
  unfold Base.q at left right ⊢
  linear_combination (p.val : Rat)^j*left + (p.val : Rat)^k*right

theorem Local.neg (h : Local p x) : Local p (-x) := by
  obtain ⟨k, a, left⟩ := h
  exact ⟨k, -a, by rw [mul_neg, left, Int.cast_neg]⟩

theorem Local.up (h : Local p x) : Local p (p.q*x) := by
  obtain ⟨k, a, left⟩ := h
  refine ⟨k, (p.val : Int)*a, ?_⟩
  rw [mul_left_comm, left]
  push_cast; rfl

theorem Local.down (h : Local p x) : Local p (x/p.q) := by
  obtain ⟨k, a, left⟩ := h
  exact ⟨k+1, a, by rw [pow_succ, mul_assoc, mul_div_cancel₀ _ p.nz, left]⟩

theorem Local.power (h : Local p x) (n : Nat) : Local p (p.q^n*x) := by
  induction n with
  | zero => simpa only [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc]; exact ih.up

theorem Base.local_run (p : Base) (w : List Bool) (v : Column)
    (a : Local p v.1) (b : Local p v.2) :
    Local p (p.run w v).1 ∧ Local p (p.run w v).2 := by
  induction w with
  | nil => exact ⟨a,b⟩
  | cons i w ih =>
    change Local p (p.letter i (p.run w v)).1 ∧ Local p (p.letter i (p.run w v)).2
    cases i with
    | false => exact ⟨ih.1.add ih.2, ih.2⟩
    | true =>
      rw [Base.letter, neg_mul]
      exact ⟨ih.2.up.neg, ih.1.down⟩

theorem Base.spine (p : Base) (w : List Bool) : Local p (p.run w (1,0)).2 :=
  (p.local_run w (1,0) ⟨0, 1, by simp⟩ ⟨0, 0, by simp⟩).2

theorem Fringe.join (a : Fringe p u) (b : Fringe p v) : Fringe p (u ++ v) := by
  induction a with
  | nil => exact b
  | step i _ ih => rw [List.append_assoc]; exact .step i ih

theorem Fringe.repeat (p : Base) (a : Trim) (k : Nat) :
    Fringe p (Base.copies (p.pad a) k) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .step a ih

theorem Base.contract (p : Base) (n : Nat) (x y : Rat) :
    p.run (copies p.squeeze n) (x,y) = (x/p.q^n, p.q^n*y) := by
  induction n with
  | zero => rw [pow_zero, div_one, one_mul]; rfl
  | succ n ih => rw [copies, join, ih, shrunk, pow_succ]; ring_nf

theorem Base.upward (p : Base) (n : Nat) (x y : Rat) :
    p.run (copies p.undo n) (x,y) = (x, y+n*x) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero]; rfl
  | succ n ih => rw [copies, join, ih, raise]; push_cast; ring_nf

theorem Base.downward (p : Base) (n : Nat) (x y : Rat) :
    p.run (copies p.shear n) (x,y) = (x, y-n*x) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, sub_zero]; rfl
  | succ n ih => rw [copies, join, ih, lower]; push_cast; ring_nf

theorem Fringe.integer (p : Base) (a : Int) :
    ∃ w, Fringe p w ∧ ∀ x y, p.run w (x,y) = (x, y + a*x) := by
  cases a with
  | ofNat n =>
    exact ⟨_, Fringe.repeat p .raise n, fun x y => by
      rw [Base.pad, Base.upward]; rfl⟩
  | negSucc n =>
    refine ⟨_, Fringe.repeat p .lower (n+1), fun x y => ?_⟩
    rw [Base.pad, Base.downward, Int.cast_negSucc]
    push_cast; ring_nf

theorem Fringe.correct (h : Local p x) :
    ∃ w, Fringe p w ∧ ∀ a b, p.run w (a,b) = (a,b+x*a) := by
  obtain ⟨k, m, hit⟩ := h
  obtain ⟨w, inGroup, line⟩ := integer p ((p.val : Int)^k*m)
  refine ⟨_, (Fringe.repeat p .stretch k).join (inGroup.join (Fringe.repeat p .squeeze k)), ?_⟩
  intro a b
  rw [Base.pad, Base.pad, p.join, p.join, p.contract, line, p.stretch]
  push_cast
  change (p.q^k*(a/p.q^k), (p.q^k*b+p.q^k*m*(a/p.q^k))/p.q^k) = _
  rw [← hit]
  have nz := p.nz
  ext <;> dsimp <;> field_simp

end Planar.Relay
