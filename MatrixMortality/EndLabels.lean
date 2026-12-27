import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Constructions.SumProd

/-!
# Prescribing both ends without changing the observed label

In a compact minimal action by continuous surjections, tag each move
by an element of a compact group. Even in the joint observation of
point and group element, forcing arbitrary initial and final factors
does not change the orbit closure.
-/

namespace MatrixMortality.EndLabels

open Set

variable {W X G : Type*} [Monoid W] [TopologicalSpace X]
  [MulAction W X] [Group G] [TopologicalSpace G]
  {tag : W →* G} {x y z : X} {g h : G}

/-- Joint approximation along one word, including its compact label. -/
def Arrow (tag : W →* G) (x y : X) (g : G) : Prop :=
  (y,g) ∈ closure (range fun i : W => (i • x,tag i))

private theorem direct (tag : W →* G) (x : X) (i : W) :
    Arrow tag x (i • x) (tag i) :=
  subset_closure (mem_range_self i)

variable [IsTopologicalGroup G]

private theorem Arrow.trans (a : Arrow tag x y g) (b : Arrow tag y z h)
    (act : ∀ i : W, Continuous fun t : X => i • t) : Arrow tag x z (h*g) := by
  let S := closure (range fun i : W => (i • x,tag i))
  have post (i : W) : (i • y,tag i*g) ∈ S := by
    let f (p : X × G) := (i • p.1,tag i*p.2)
    have cont : Continuous f :=
      ((act i).comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
    refine closure_minimal (s := range fun j : W => (j • x,tag j))
      (t := f ⁻¹' S) (range_subset_iff.mpr fun j => ?_)
      (isClosed_closure.preimage cont) a
    exact subset_closure ⟨i*j,by simp [f,mul_smul]⟩
  let f (p : X × G) := (p.1,p.2*g)
  have cont : Continuous f := continuous_fst.prodMk (continuous_snd.mul continuous_const)
  exact closure_minimal (t := f ⁻¹' S) (range_subset_iff.mpr post)
    (isClosed_closure.preimage cont) b

variable [CompactSpace X] [T2Space X] [CompactSpace G]

private theorem Arrow.undo (a : Arrow tag x y g)
    (act : ∀ i : W, Continuous fun t : X => i • t)
    (dense : ∀ t : X, DenseRange fun i : W => i • t) : Arrow tag y x g⁻¹ := by
  let S := closure (range fun i : W => (i • y,tag i))
  have full : x ∈ Prod.fst '' S := by
    refine closure_minimal (s := range fun i : W => i • y) (t := Prod.fst '' S)
      (range_subset_iff.mpr fun i => ⟨(i • y,tag i),direct tag y i,rfl⟩)
      (IsCompact.image (isClosed_closure.isCompact) continuous_fst).isClosed (dense y x)
  obtain ⟨⟨z,h⟩,returning,rfl⟩ := full
  have back : Arrow tag y z h := returning
  have loop := a.trans back act
  have powers (n : ℕ) : Arrow tag z z ((h*g)^n) := by
    induction n with
    | zero => simpa using direct tag z 1
    | succ n ih => rw [pow_succ]; exact loop.trans ih act
  have rev : Arrow tag z z (h*g)⁻¹ := by
    let f (t : G) := (z,t)
    have cont : Continuous f := continuous_const.prodMk continuous_id
    have close : (h*g)⁻¹ ∈ closure (range ((h*g)^· : ℕ → G)) := by
      rw [← closure_range_zpow_eq_pow]
      exact subset_closure ⟨-1,by simp⟩
    exact closure_minimal (t := f ⁻¹' closure (range fun i : W => (i • z,tag i)))
      (range_subset_iff.mpr powers) (isClosed_closure.preimage cont) close
  simpa using back.trans rev act

/-- Fix the first factor u and last factor v in time order. Even a
finite quotient label can be required to agree with that of w. -/
theorem both_ends (tag : W →* G) (act : ∀ i : W, Continuous fun t : X => i • t)
    (dense : ∀ t : X, DenseRange fun i : W => i • t)
    (onto : ∀ i : W, Function.Surjective fun t : X => i • t) (u v w : W) (x : X) :
    (w • x,tag w) ∈ closure (range fun i : W => ((v*i*u) • x,tag (v*i*u))) := by
  obtain ⟨y,hy⟩ := onto v (w • x)
  have left := (direct tag x u).undo act dense
  have right := (direct tag y v).undo act dense
  change v • y = w • x at hy
  rw [hy] at right
  have inner := (left.trans (direct tag x w) act).trans right act
  let f (p : X × G) := (v • p.1,tag v*p.2*tag u)
  have cont : Continuous f :=
    ((act v).comp continuous_fst).prodMk
      ((continuous_const.mul continuous_snd).mul continuous_const)
  let S := closure (range fun i : W => ((v*i*u) • x,tag (v*i*u)))
  have main : f (y,(tag v)⁻¹*(tag w*(tag u)⁻¹)) ∈ S := by
    refine closure_minimal (t := f ⁻¹' S) (s := range fun i : W => (i • (u • x),tag i))
      (range_subset_iff.mpr fun i => ?_) (isClosed_closure.preimage cont) inner
    exact subset_closure ⟨i,by simp [f,mul_smul]⟩
  simpa [f,hy,S] using main

end MatrixMortality.EndLabels
