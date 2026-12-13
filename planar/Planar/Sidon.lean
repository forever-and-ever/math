import Planar.Wire

/-!
# A ruler for the states

Powers of two have distinct directed differences off the diagonal: the
2-adic valuation of a positive difference recovers its smaller endpoint.
Only existence of the finite ruler matters, not its size.
-/

namespace Planar.Prism

/-- Each nonzero displacement identifies both endpoints. -/
structure Ruler (V : Type) where
  /-- Upper bound for the offsets. -/
  span : Nat
  /-- Position of a state. -/
  loc : V → Nat
  short : ∀ i, loc i ≤ span
  unique : Function.Injective loc
  sidon : ∀ {i j a b}, i ≠ j → (loc i : Int) - loc j = loc a - (loc b : Int) →
    i = a ∧ j = b

private theorem smaller {i j a b : Nat} (h : j < i) (k : b < a)
    (eq : (2:Int)^i - 2^j = 2^a - 2^b) : j≤b := by
  by_contra! lt
  have get (t : Nat) (p : b < t) : (2:Int)^(b+1) ∣ 2^t := pow_dvd_pow _ p
  have bad := dvd_sub (get a k) (dvd_sub (get i (lt.trans h)) (get j lt))
  rw [eq, sub_sub_cancel] at bad
  obtain ⟨z,wrong⟩ := bad
  rw [pow_succ,mul_assoc] at wrong
  have impossible := mul_left_cancel₀ (by positivity : (2:Int)^b ≠ 0)
    ((mul_one ((2:Int)^b)).trans wrong)
  omega

private theorem positive {i j a b : Nat}
    (h : j < i) (eq : (2:Int)^i - 2^j = 2^a - 2^b) : i=a ∧ j=b := by
  have inc : StrictMono (fun n : Nat => (2:Int)^n) := pow_right_strictMono₀ (by decide)
  have big : (2:Int)^j < 2^i := inc h
  have k : b < a := inc.lt_iff_lt.mp (show (2:Int)^b < 2^a by omega)
  have same := Nat.le_antisymm (smaller h k eq) (smaller k h eq.symm)
  rw [same] at eq
  exact ⟨inc.injective (sub_left_inj.mp eq),same⟩

theorem ruler_exists (V : Type) [Finite V] : Nonempty (Ruler V) := by
  letI := Fintype.ofFinite V
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let f := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Fin.ext h)
  have inc : StrictMono (fun k : Nat => 2^k : Nat → Nat) := pow_right_strictMono₀ (by decide)
  refine ⟨⟨2^n,fun i => 2^f i,fun i => (inc (e i).isLt).le,inc.injective.comp inj,?_⟩⟩
  intro i j a b ne eq
  push_cast at eq
  rcases lt_or_gt_of_ne (inj.ne ne) with lt|gt
  · obtain ⟨h,k⟩ := positive lt (a := f b) (b := f a) (by omega)
    exact ⟨inj k,inj h⟩
  · obtain ⟨h,k⟩ := positive gt eq
    exact ⟨inj h,inj k⟩

end Planar.Prism
