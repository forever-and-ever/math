import Planar.Engrave

/-!
# The finite-state compiler

Two bit deletions and one affine guess realize every ordinary edge.
Each extra port costs exactly one more matrix. The budget strictly
decreases on a decoded step, even if the graph has silent cycles.
-/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} {m : Machine V} {z : Goal V} {n : Nat} {i j : V} {a b d r : Int}

/-- Physical success from a logical configuration. -/
def Run (m : Machine V) (z : Goal V) (n : Nat) (i : V) (a b : Int) :=
  m.Hit z n (m.graph.point i a b)

/-- There is no prescribed bound in the constructive direction. -/
def Can (m : Machine V) (z : Goal V) (i : V) (a b : Int) :=
  m.Win z (m.graph.point i a b)

/-- Necessary effects of a first port. -/
structure Fired (m : Machine V) (z : Goal V) (n : Nat) (p : Tap V) (a b : Int) : Prop where
  fit : m.graph.Z^p.skip ∣ m.graph.gain*a
  next : ∀ u, a=m.graph.Z^p.skip*u →
    ∃ k<n, m.Run z k p.dst (-u) (b+m.graph.Z*p.weight*u)

private theorem fire {p : Tap V} {k : Nat} (unit : ¬P ∣ b) (lt : k<n)
    (tail : m.Hit z k ((m.graph.tap p).act (m.graph.point p.src a b))) :
    m.Fired z n p a b := by
  have ok := tail.localAt ((m.graph.tap p).nz (m.graph.live _ _ unit).1)
  refine ⟨m.graph.tap_div _ _ unit ok,fun u eq => ?_⟩
  rw [eq] at tail
  exact ⟨k,lt,tail.transfer (m.graph.tap_act _ _ _)⟩

theorem decode (unit : ¬P ∣ b) (small : -100 ≤ d ∧ d ≤ 100) (eq : a=d*b+m.graph.Z*r)
    (run : m.Run z n i a b) :
    (i=z.state ∧ a*z.b=z.a*b) ∨
    (∃ p ∈ m.ports, i=p.src ∧ m.Fired z n p a b) ∨
    ∃ j, m.graph.edge i j ∧ d=m.graph.label j ∧ ∃ k<n, m.Run z k j r b := by
  subst a
  rw [Run,Graph.point,m.graph.start] at run
  rcases run.corridor (m.graph.initial _ _ _ unit) (mul_unit m.graph.clear unit) with
    special|⟨t,l,bit,room,k,lt,next⟩
  · unfold Special at special
    rw [← m.graph.start] at special
    rcases special with ⟨_,line⟩|⟨p,mem,tag,k,lt,tail⟩
    · exact .inl (m.graph.inject unit z.unit line)
    · have eq := Graph.Header.unique (mul_unit m.graph.clear unit)
        (m.graph.header i _ _) tag
      subst i
      exact .inr (.inl ⟨p,mem,rfl,fire unit lt tail⟩)
  · rw [m.graph.stroke_eq _ _ _ _ _ room] at next
    obtain ⟨j,ok,label,out⟩ := Graph.read small unit bit next
    exact .inr (.inr ⟨j,ok,label,k,lt,out⟩)

theorem encode (edge : m.graph.edge i j) (label : d=m.graph.label j)
    (eq : a=d*b+m.graph.Z*r) (win : m.Can z j r b) : m.Can z i a b := by
  subst a d
  rw [Can,Graph.point,m.graph.start]
  refine Win.corridor (m.graph.u.short j) ?_
  rw [m.graph.stroke_eq _ _ _ _ _ (m.graph.u.short j),Graph.payload,one_mul]
  exact Win.write (m.graph.write edge) win

theorem issue {p : Tap V} (mem : p ∈ m.ports) (eq : a=m.graph.Z^p.skip*r)
    (win : m.Can z p.dst (-r) (b+m.graph.Z*p.weight*r)) : m.Can z p.src a b := by
  subst a
  exact Win.step (tap mem) win (m.graph.tap_act _ _ _)

theorem finish (m : Machine V) (z : Goal V) : m.Can z z.state z.a z.b :=
  ⟨0,.done (.refl _)⟩

end
end Planar.Prism.Machine
