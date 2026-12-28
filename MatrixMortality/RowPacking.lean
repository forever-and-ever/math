import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Packing principal ideals

Equal labels can be extended, in parallel, by rows whose integer
offsets fit in an interval of bounded length relative to the
size of a row. Then any two principal right ideals with equal
labels meet. The opposite monoid gives the other end.
-/

namespace MatrixMortality.RowPacking

open Finset

variable {M H : Type*} [Monoid M] [Monoid H]

/-- A row of size n in each of the given right ideals, presented
in a common integer coordinate. Equal addresses give equal maps. -/
def Packed {ι : Type*} (K : ℕ) (f : ι → M) : Prop :=
  ∃ (D : Finset ℤ) (start : ℤ) (shift : ι → ℤ) (tail : ℤ → M),
    D.Nonempty ∧
    (∀ i d, d ∈ D → shift i+d ∈ Ico start (start + (K*D.card : ℕ))) ∧
    ∀ i j d e, d ∈ D → e ∈ D → shift i+d = shift j+e → f i*tail d = f j*tail e

private def Apart {ι : Type*} (f : ι → M) : Prop :=
  ∀ i j x y, f i*x = f j*y → i = j

private theorem bound {n K : ℕ} {f : Fin n → M} (sep : Apart f) (pack : Packed K f) :
    n ≤ K := by
  obtain ⟨D,start,shift,tail,live,inside,code⟩ := pack
  let tr (x : Fin n × D) : ↥(Ico start (start + (K*D.card : ℕ))) :=
    ⟨shift x.1+x.2, inside _ _ x.2.property⟩
  have inj : Function.Injective tr := by
    rintro ⟨i,⟨d,hd⟩⟩ ⟨j,⟨e,he⟩⟩ eq
    have same : shift i+d = shift j+e := congrArg Subtype.val eq
    have ij := sep i j (tail d) (tail e) (code i j d e hd he same)
    subst j
    exact Prod.ext rfl (Subtype.ext (add_left_cancel same))
  have size := Fintype.card_le_of_injective tr inj
  have estimate : n*D.card ≤ K*D.card := by
    have clean : ((K : ℤ) * (D.card : ℤ)).toNat = K*D.card := by
      rw [← Nat.cast_mul, Int.toNat_natCast]
    simpa [Fintype.card_prod, Int.card_Ico, clean] using size
  exact Nat.le_of_mul_le_mul_right estimate (card_pos.mpr live)

variable [IsLeftCancelMul M]

private theorem split (χ : M →* H) (u v : M) (same : χ u = χ v)
    (disjoint : ∀ x y, u*x ≠ v*y) (n : ℕ) :
    ∃ f : Fin (n+1) → M, Apart f ∧ ∀ i j, χ (f i) = χ (f j) := by
  induction n with
  | zero => exact ⟨fun _ => u, fun i j _ _ _ => Fin.ext (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨f,sep,flat⟩ := ih
    let g : Fin (n+2) → M := Fin.cons (v*f 0) fun i => u*f i
    have head : g 0 = v*f 0 := Fin.cons_zero _ _
    have rest (i : Fin (n+1)) : g i.succ = u*f i := Fin.cons_succ _ _ _
    have hue (i : Fin (n+2)) : χ (g i) = χ v * χ (f 0) := by
      cases i using Fin.cases with
      | zero => rw [head, map_mul]
      | succ i => rw [rest, map_mul, same, flat i 0]
    refine ⟨g, ?_, fun i j => (hue i).trans (hue j).symm⟩
    intro i j x y eq
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        exact False.elim (disjoint (f j*y) (f 0*x)
          (by simpa [head, rest, mul_assoc] using eq.symm))
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact False.elim (disjoint (f i*x) (f 0*y) (by simpa [head, rest, mul_assoc] using eq))
      | succ j =>
        have e : u*(f i*x) = u*(f j*y) := by simpa [rest, mul_assoc] using eq
        exact congrArg Fin.succ (sep i j x y (mul_left_cancel e))

/-- It suffices to pack K+1 translates at relative cost K. -/
theorem merge (χ : M →* H) {K : ℕ}
    (pack : ∀ f : Fin (K+1) → M, (∀ i j, χ (f i) = χ (f j)) → Packed K f)
    (u v : M) (same : χ u = χ v) : ∃ x y, u*x = v*y := by
  by_contra no
  obtain ⟨f,sep,flat⟩ := split χ u v same (fun x y eq => no ⟨x,y,eq⟩) K
  exact Nat.not_succ_le_self K (bound sep (pack f flat))

end MatrixMortality.RowPacking
