import Planar.Rotate

/-! # Transfer balances of the six words -/

namespace Planar.Shuttle

/-- One inverse fraction consumes one prime and supplies the other. -/
def Ratio.Move : Ratio → Nat → Nat → Nat → Nat → Prop
  | .two,a,b,c,d => a=c+1 ∧ d=b+1
  | .three,a,b,c,d => c=a+3 ∧ b=d+1

namespace Paths

/-- Execution with exact division at each letter. -/
inductive Trip : List Ratio → Nat → Nat → Nat → Nat → Prop
  | nil {a b} : Trip [] a b a b
  | cons {a b c d i j w} {r : Ratio} (step : r.Move a b i j) (tail : Trip w i j c d) :
      Trip (r::w) a b c d

private def test : List Ratio → Nat → Nat → Nat → Nat → Bool
  | [],a,b,c,d => a==c && b==d
  | .two::w,a,b,c,d => a>0 && test w (a-1) (b+1) c d
  | .three::w,a,b,c,d => b>0 && test w (a+3) (b-1) c d

variable {w : List Ratio} {a b c d x y i j : Nat} {s : Side}

private theorem paid (h : test w a b c d=true) : Trip w a b c d := by
  induction w generalizing a b with
  | nil =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1,h.2]
    exact .nil
  | cons r w ih =>
    cases r with
    | two =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons ⟨by omega,rfl⟩ (ih h.2)
    | three =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons ⟨rfl,by omega⟩ (ih h.2)

private def rate : Side → Pen → Bool
  | .left,p => test (word .left p) unit 0 0 (3*unit)
  | .right,p => test (word .right p) 0 unit (5*unit) 0

-- Check that every prefix is funded, including all 2160 letters on the left.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem bills : every rate=true := by decide +kernel

private theorem left (p) : Trip (word .left p) unit 0 0 (3*unit) :=
  paid (of_every (f := rate) bills .left p)

private theorem right (p) : Trip (word .right p) 0 unit (5*unit) 0 :=
  paid (of_every (f := rate) bills .right p)

theorem Trip.shift (h : Trip w a b c d) (x y : Nat) :
    Trip w (a+x) (b+y) (c+x) (d+y) := by
  induction h with
  | nil => exact .nil
  | @cons a b c d i j w r step _ ih =>
    refine .cons ?_ ih
    cases r <;> simp only [Ratio.Move] at step ⊢ <;> omega

theorem Trip.compare (h : Trip w a b c d) (k : Trip w x y i j) :
    c+x=a+i ∧ d+y=b+j := by
  induction h generalizing x y with
  | nil => cases k; omega
  | @cons a b c d l m w r step _ ih =>
    cases k with
    | cons hit later =>
      have := ih later
      cases r <;> simp only [Ratio.Move] at step hit <;> omega

theorem fund (p : Pen) (move : s.Move a b c d) :
    Trip (word s p) (unit*a) (unit*b) (unit*c) (unit*d) := by
  cases s with
  | left =>
    convert (left p).shift (unit*c) (unit*b) using 1 <;>
      simp only [Side.Move,unit] at move ⊢ <;> omega
  | right =>
    convert (right p).shift (unit*a) (unit*d) using 1 <;>
      simp only [Side.Move,unit] at move ⊢ <;> omega

theorem transfer {p : Pen} (paid : Trip (word s p) (unit*a) (unit*b) c d) :
    ∃ x y, c=unit*x ∧ d=unit*y ∧ s.Move a b x y := by
  cases s with
  | left =>
    have := paid.compare (left p)
    refine ⟨a-1,b+3,?_,?_,?_,rfl⟩ <;> simp only [unit] at this ⊢ <;> omega
  | right =>
    have := paid.compare (right p)
    refine ⟨a+5,b-1,?_,?_,rfl,?_⟩ <;> simp only [unit] at this ⊢ <;> omega

end Paths
end Planar.Shuttle
