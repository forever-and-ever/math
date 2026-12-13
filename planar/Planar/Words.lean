import Planar.Taps

/-! # Unrestricted words, read backwards from the target -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section

/-- A destination point and its state. -/
structure Goal (V : Type) where
  /-- Terminal state. -/
  state : V
  /-- Register on arrival. -/
  x : R
  small : |x|≤2

variable {V : Type}

/-- Physical coordinate of one state and its register. -/
def Graph.point (g : Graph V) (i : V) (s : R) := g.lens.place (g.state i s)

theorem Graph.frame (g : Graph V) (i : V) (s : R) :
    g.point i s=g.gate i+g.K*s := by
  unfold point gate state K Lens.place
  ring

theorem Graph.point_tight (g : Graph V) (i : V) {s : R} (h : |s|≤2) :
    Cell.Tight g.lens (g.point i s) := by
  have tiny : grid*g.lens.scale*grain^g.focus≤420 :=
    (mul_le_mul_of_nonneg_left (short_power g.focus_pos)
      (mul_pos (by norm_num [grid]) g.lens.scale_pos).le).trans g.lens.narrow
  have width : |grid*g.K| ≤ 840 := by
    rw [K,gain,← mul_assoc,← mul_assoc]
    have nonneg := mul_pos (mul_pos (by norm_num [grid] : (0:R)<grid)
      g.lens.scale_pos) (pow_pos grain_pos g.focus)
    exact cap_mul ((abs_of_pos nonneg).le.trans tiny) g.U_le (by norm_num)
  rw [Cell.Tight,g.frame,add_sub_right_comm,mul_add,← mul_assoc _ g.K]
  exact cap_add (g.gate_near _) (cap_mul width h (show (840:R)*2≤1680 by norm_num)) (by norm_num)

namespace Machine
variable (m : Machine V) (z : Goal V)

theorem inverseReflection_tight {x : R} (h : Inside x) : Cell.Tight m.graph.lens (m.inverseReflection x) := by
  have close : Cell.Tight m.graph.lens (m.graph.gate m.dst) := (m.graph.gate_near _).trans
    (by norm_num)
  have a := m.graph.admitted close
  let t := m.graph.gate m.dst-x
  have gap : |t|≤1 := by
    unfold t
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,h.1,h.2]
  have lean : 1≤2*|1+m.shear*t| := by
    have near := mul_le_mul_of_nonneg_left gap (abs_nonneg m.shear)
    rw [← abs_mul] at near
    linarith only [near,m.shear_small,neg_le_abs (m.shear*t),le_abs_self (1+m.shear*t)]
  exact m.graph.tight _ (cap_ratio gap lean (by norm_num))

/-- A successful word, with any budget at least its length. -/
inductive Hit : Nat → R → Prop
  | done {n} : Hit n (m.graph.point z.state z.x)
  | bit {n k x} (b : Bool) (lt : k<n) (tail : Hit k x) : Hit n (m.graph.lens.letter b x)
  | cut {n k x} (lt : k<n) (tail : Hit k x) : Hit n (m.inverseReflection x)

/-- A hit not starting with an affine letter. -/
def Port (n : Nat) (x : R) :=
  x=m.graph.point z.state z.x ∨ ∃ k<n, ∃ y, m.Hit z k y ∧ x=m.inverseReflection y

theorem reader : Cell.Reader m.graph.lens (m.Hit z) (m.Port z) := by
  have safe {n : Nat} {x : R} (r : m.Hit z n x) : Inside x ∧ (pole ∣ x ∨ pole ∣ x-1) := by
    induction r with
    | done =>
      exact ⟨m.graph.admitted (m.graph.point_tight _ z.small),.inl (dvd_add
        m.graph.lens.origin_low (dvd_mul_of_dvd_left
          ((dvd_pow_self _ (show (8:Nat)≠0 by decide)).trans m.graph.lens.scale_low) _))⟩
    | bit b _ _ ih => exact ⟨m.graph.lens.in_letter b ih.1,m.graph.lens.low b ih.2⟩
    | cut _ _ ih =>
      exact ⟨m.graph.admitted (m.inverseReflection_tight ih.1),.inl (dvd_add
        (m.graph.gate_low _) (dvd_mul_of_dvd_left m.graph.Z_low _))⟩
  refine ⟨safe,?_,?_⟩
  · rintro n x (rfl|⟨_,_,_,tail,rfl⟩)
    · exact m.graph.point_tight _ z.small
    · exact m.inverseReflection_tight (safe tail).1
  · intro n x h
    cases h with
    | done => exact .inl (.inl rfl)
    | bit b lt tail => exact .inr ⟨b,_,_,lt,tail,rfl⟩
    | cut lt tail => exact .inl (.inr ⟨_,lt,_,tail,rfl⟩)

end Machine

end
end Planar.Prism
