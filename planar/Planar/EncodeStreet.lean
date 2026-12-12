import Planar.Settlement

/-!
# Walking to a tooth

All landings are below every horizontal bar. A walk ascends its own
column, turns right along the bar, then takes a single step up to a
permitted tooth. A last test instead opens the way to the answer column.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

variable {x i l c j d s : Nat}

theorem entry (x : Nat) (small : s≤278) (low : l<5999) : Site x l (input s) :=
  ⟨by unfold slots; omega,s,.inputLine small (.inl (by unfold row; omega))⟩

theorem endSite (x : Nat) : Site x last goal :=
  ⟨by decide,1,.answer le_rfl⟩

theorem exitSite (small : s≤278) (req : Request x s d) : Site x (row s+1) d :=
  ⟨by unfold row slots; omega,s,.tooth small req⟩

private theorem climb (le : l≤j) (along : ∀ i, l ≤ i → i≤j → Site x i c) :
    Reaches program.Step (pack x l c) (pack x j c) := by
  induction j, le using Nat.le_induction with
  | base => exact .refl _
  | succ j h ih =>
    have a := along j h (by omega)
    have b := along (j+1) (by omega) le_rfl
    exact (ih fun i lo hi => along i lo (by omega)).tail
      (rise_encode (encode a) (encode b) b (.inl ⟨rfl,rfl⟩))

private theorem traverse (le : c≤d) (along : ∀ i, c ≤ i → i≤d → Site x l i) :
    Reaches program.Step (pack x l c) (pack x l d) := by
  induction d, le using Nat.le_induction with
  | base => exact .refl _
  | succ d h ih =>
    have a := along d h (by omega)
    have b := along (d+1) (by omega) le_rfl
    exact (ih fun i lo hi => along i lo (by omega)).tail
      (slide_encode (encode a) (encode b) b)

private theorem reachBar (x : Nat) (small : s≤278) (low : l<5999) :
    Reaches program.Step (pack x l (input s)) (pack x (row s) (input s)) :=
  climb (by unfold row; omega) fun _ _ hi =>
    ⟨by unfold row at hi; unfold slots; omega,s,.inputLine small (.inl hi)⟩

theorem route (small : s≤278) (low : l<5999) (req : Request x s d) :
    Reaches program.Step (pack x l (input s)) (pack x (row s+1) d) := by
  have src := input_bound small
  have dst := req.bound
  have le : input s≤d := by omega
  have bar (i : Nat) (lo : input s ≤ i) (hi : i≤d) : Site x (row s) i :=
    ⟨by unfold row slots; omega,s,.bar small lo (by unfold goal; omega)
      (fun eq => False.elim (by unfold goal at eq; omega))⟩
  have a := bar d le le_rfl
  have b := exitSite small req
  exact ((reachBar x small low).trans (traverse le bar)).tail
    (rise_encode (encode a) (encode b) b (.inl ⟨rfl,rfl⟩))

theorem report (small : s≤278) (low : l<5999) (test : Tests x s 1) :
    Reaches program.Step (pack x l (input s)) (pack x last goal) := by
  have le : input s≤goal := by have := input_bound small; unfold goal; omega
  have top : row s≤last := by unfold row last; omega
  have bar (i : Nat) (lo : input s ≤ i) (hi : i≤goal) : Site x (row s) i := by
    refine ⟨lt_of_le_of_lt top (by decide),?_⟩
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact ⟨s,.bar small lo lt (fun _ => test)⟩
    · exact ⟨1,.answer top⟩
  exact ((reachBar x small low).trans (traverse le bar)).trans
    (climb top fun _ _ hi => ⟨lt_of_le_of_lt hi (by decide),1,.answer hi⟩)

theorem increment (x : Nat) (low : l<5999) :
    Reaches program.Step (pack x l (input 278)) (pack (x+1) 0 (input 278)) := by
  have column (i : Nat) (_ : l ≤ i) (h : i≤slots-1) : Site x i (input 278) :=
    ⟨by unfold slots at h ⊢; omega,278,.inputLine le_rfl (.inr rfl)⟩
  have le : l≤slots-1 := by unfold slots; omega
  have exit := column _ le le_rfl
  have start := entry (x+1) (s := 278) le_rfl (l := 0) (by decide)
  exact (climb le column).tail (rise_encode (encode exit) (encode start) start (.inr ⟨rfl,rfl,rfl⟩))

end Planar.Street
