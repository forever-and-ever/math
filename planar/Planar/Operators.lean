import Planar.Projective

/-! # No restriction on the order of the three matrices -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (m : Machine V)

/-- The two affine inverse branches and the inverse reflection. -/
def branch : Option Bool → R → R
  | none => m.inverseReflection
  | some b => m.graph.lens.letter b

theorem exists_matrix (letter : Option Bool) : ∃ f, Realizes (m.branch letter) f := by
  let g := m.graph
  match letter with
  | none =>
    let s := g.gate m.src
    let t := g.gate m.dst
    let w := m.shear
    refine represent _ (-s*w-g.Z) (s+s*w*t+g.Z*t) (-w) (1+w*t) ?_ ?_
    · rw [show (-s*w-g.Z)*(1+w*t)-(s+s*w*t+g.Z*t)*(-w)= -g.Z by ring]
      exact neg_ne_zero.mpr g.Z_pos.ne'
    · intro x
      change m.inverseReflection x*_=_
      linear_combination m.equation x
  | some false =>
    refine represent _ (-g.lens.A) g.lens.A 0 1 ?_ ?_
    · simpa using g.lens.ranges.1.ne'
    · intro x
      change g.lens.A*(1-x)*_=_
      ring
  | some true =>
    refine represent _ (-g.lens.B) 1 0 1 ?_ ?_
    · simpa using g.lens.ranges.2.2.1.ne'
    · intro x
      change (1-g.lens.B*x)*_=_
      ring

/-- Choose representatives once, independently of the input. -/
def matrix (b : Option Bool) := Classical.choose (m.exists_matrix b)

theorem correct (b : Option Bool) : Realizes (m.branch b) (m.matrix b) :=
  Classical.choose_spec (m.exists_matrix b)

/-- Fixed generators, in physical coordinates. -/
def matrices := [some false,some true,none].map m.matrix

theorem nonsingular : ∀ f ∈ m.matrices, f.Nonsingular := by
  intro f mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact (m.correct b).nonsingular

/-- A word ending at a graph point pulls any input line back into the reader. -/
theorem pullback {z : Goal V} (v : Vec2)
    (reach : ProjectivelyReachable (m.matrices.map IntMatrix2.cast) v
      (ray (m.graph.point z.state z.x))) :
    ∃ n y, m.Hit z n y ∧ SameLine v (ray y) := by
  obtain ⟨w, ok, line⟩ := reach
  obtain ⟨xs, allowed, rfl⟩ := lift_word
    (letters := [some false, some true, none]) (f := m.matrix) ok
  clear ok allowed
  induction xs generalizing v with
  | nil =>
    have same : SameLine v (ray (m.graph.point z.state z.x)) := by
      simpa only [List.map_nil, matrixWordProduct_nil, Matrix2.apply_identity] using line
    exact ⟨0, _, .done, same⟩
  | cons b xs ih =>
    have tail : SameLine
        ((matrixWordProduct (xs.map fun a => (m.matrix a).cast)).apply
          ((m.matrix b).cast.apply v)) (ray (m.graph.point z.state z.x)) := by
      simpa only [List.map_cons, matrixWordProduct_cons, Matrix2.apply_mul] using line
    obtain ⟨k, y, hit, eq⟩ := ih _ tail
    refine ⟨k + 1, m.branch b y, ?_, (m.correct b).back eq⟩
    cases b with
    | none => exact .cut (Nat.lt_succ_self _) hit
    | some b => exact .bit b (Nat.lt_succ_self _) hit

theorem unrestricted {z : Goal V} (x : R) :
    ProjectivelyReachable (m.matrices.map IntMatrix2.cast) (ray x)
      (ray (m.graph.point z.state z.x)) ↔ ∃ n, m.Hit z n x := by
  let letters : List (Option Bool) := [some false,some true,none]
  have first (b : Option Bool) : (m.matrix b).cast ∈ m.matrices.map IntMatrix2.cast := by
    have h : b ∈ letters := by
      cases b with
      | none => simp [letters]
      | some b => cases b <;> simp [letters]
    exact List.mem_map_of_mem (List.mem_map_of_mem h)
  constructor
  · intro reach
    obtain ⟨n, y, hit, h⟩ := m.pullback (z := z) (ray x) reach
    exact ⟨n,(same_ray h).symm ▸ hit⟩
  · have step (b : Option Bool) (y : R)
        (tail : ProjectivelyReachable (m.matrices.map IntMatrix2.cast)
          (ray y) (ray (m.graph.point z.state z.x))) :
        ProjectivelyReachable (m.matrices.map IntMatrix2.cast) (ray (m.branch b y))
          (ray (m.graph.point z.state z.x)) := by
      obtain ⟨ys,ok,h⟩ := tail
      refine ⟨_::ys,wordOver_cons (first b) ok,?_⟩
      rw [matrixWordProduct_cons,Matrix2.apply_mul]
      exact (((m.correct b).forward y).apply _).trans h
    rintro ⟨_,hit⟩
    induction hit with
    | done => exact ⟨[],wordOver_nil _,by rw [matrixWordProduct_nil,Matrix2.apply_identity]; exact .refl _⟩
    | bit b _ _ ih => exact step (some b) _ ih
    | cut _ _ ih => exact step none _ ih

end
end Planar.Prism.Machine
