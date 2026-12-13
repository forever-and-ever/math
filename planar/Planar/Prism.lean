import Planar.Mirror

/-! # A finite-state reader in three nonsingular matrices -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {i j : V} {n : Nat} {a b r : R} {d : Int}

/-- Successful words of bounded length, at a unit denominator. -/
def Run (m : Machine V) (z : Goal V) (n : Nat) (i : V) (a b : R) :=
  ∃ u : IsUnit b, m.Read z n (m.graph.state i (ratio a u))

/-- A successful word, with no length restriction. -/
def Can (m : Machine V) (z : Goal V) (i : V) (a b : R) :=
  ∀ u : IsUnit b, m.Win z (m.graph.state i (ratio a u))

/-- Conditions on a use of the reflection. -/
structure Fired (m : Machine V) (z : Goal V) (n : Nat) (a b : R) : Prop where
  fit : pole ∣ a
  next : ∀ r, a=m.graph.Z*r → ∃ k<n, m.Run z k m.dst (-r) (b-m.weightAt r)

private theorem reflectionStep {k : Nat} {x : R} (lt : k<n) (u : IsUnit b)
    (eq : m.graph.point m.src (ratio a u)=m.inverseReflection x) (tail : m.Hit z k x) :
    m.Fired z n a b := by
  let g := m.graph
  refine ⟨?_,?_⟩
  · have h := eq
    rw [g.frame,inverseReflection] at h
    have div : g.Z ∣ g.K*a := by
      have hit := dvd_mul_of_dvd_left (show g.Z ∣ g.K*ratio a u from
        ⟨_,add_left_cancel h⟩) b
      rwa [mul_assoc,restore] at hit
    have fine := (pow_dvd_pow grain g.bounds.2.2.2).trans div
    rw [pow_succ,Graph.K,Graph.gain,mul_left_comm g.lens.scale, mul_assoc _ _ a] at fine
    have strip := (mul_dvd_mul_iff_left (pow_ne_zero _ grain_ne)).mp fine
    rw [Lens.scale,show grain=q^8*q^6 from pow_add q 8 6] at strip
    rw [mul_assoc (q^8),mul_assoc (q^8)] at strip
    have nz : q≠0 := ne_of_lt (by linarith only [q_range.2])
    have raw := (mul_dvd_mul_iff_left (pow_ne_zero 8 nz)).mp strip
    rw [mul_assoc g.lens.gain] at raw
    exact cancel_unit g.unscaled (cancel_unit g.lens.gain_unit
      ((q_pole.trans (dvd_pow_self _ (by decide : (6:Nat)≠0))).trans raw))
  · rintro r rfl
    have same := m.injective ((m.reflected u r).trans eq)
    exact ⟨k,lt,m.preserve u r,by rw [← same] at tail; exact tail⟩

theorem decode (small : -100≤d ∧ d≤100) (light : |r|≤50000000)
    (large : 1≤2*|b|) (eq : a=d*b+m.graph.Z*r) (run : m.Run z n i a b) :
    (i=z.state ∧ a=z.x*b) ∨ (i=m.src ∧ m.Fired z n a b) ∨
    ∃ j, m.graph.edge i j ∧ d=m.graph.label j ∧ ∃ k<n, m.Run z k j r b := by
  obtain ⟨u,hit⟩ := run
  have line : ratio a u=d+m.graph.Z*ratio r u := ratio_unique u (by
    rw [add_mul,mul_assoc,restore,eq])
  rw [line] at hit
  rcases route small (cap_ratio light large (by norm_num)) hit with special|⟨j,h,tag,k,lt,out⟩
  · rw [← line] at special
    rcases special with stop|⟨k,lt,y,tail,cut⟩
    · have same := mul_left_cancel₀ m.graph.lens.scale_pos.ne' (add_left_cancel stop)
      obtain ⟨tag,reached⟩ := m.graph.inject same
      exact .inl ⟨tag,by rw [← reached,restore]⟩
    · obtain rfl := Graph.Header.unique (m.graph.header i (ratio a u)) (m.graph.special cut)
      exact .inr (.inl ⟨rfl,reflectionStep lt u cut tail⟩)
  · exact .inr (.inr ⟨j,h,tag,k,lt,u,out⟩)

theorem encode (edge : m.graph.edge i j) (label : d=m.graph.label j)
    (eq : a=d*b+m.graph.Z*r) (win : m.Can z j r b) : m.Can z i a b := by
  intro u
  rw [ratio_unique u (show (d+m.graph.Z*ratio r u)*b=a by rw [add_mul,mul_assoc,restore,eq])]
  exact write edge label (win u)

theorem issue (eq : a=m.graph.Z*r) (win : m.Can z m.dst (-r) (b-m.weightAt r)) :
    m.Can z m.src a b := by
  intro u
  obtain ⟨k,hit⟩ := win (m.preserve u r)
  refine ⟨k+1,?_⟩
  change m.Hit z _ (m.graph.point _ _)
  rw [eq,← m.reflected]
  exact .cut (Nat.lt_succ_self _) hit

theorem finish (m : Machine V) (eq : ∀ u : IsUnit b, ratio a u=z.x) :
    m.Can z z.state a b := by
  intro u
  rw [eq u]
  exact ⟨0,.done⟩

end
end Planar.Prism.Machine
