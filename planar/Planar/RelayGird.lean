import Planar.RelayLacquer

/-!
# Cells and the half-open intervals they cover
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

/-- Tile types at each centre, before choosing socket settings. -/
abbrev Gird := ℤ → Tile

/-- All three values at each centre. -/
abbrev Canvas := ℤ → Tint

namespace Gird

variable (k : Gird) (x : Canvas)

/-- First digit of the window around centre z. -/
def cut (z : ℤ) := digitAt z - (k z).lead

/-- Window at a physical cell, including the spacer up to the next one. -/
def cell (z : ℤ) := (k z).window (k (z+1)) (x z)

/-- A list of consecutive windows. -/
def row (z : ℤ) : ℕ → List Window
  | 0 => []
  | n+1 => k.cell x z :: row (z+1) n

theorem nil (z : ℤ) : k.row x z 0 = [] := rfl

theorem succ (z : ℤ) (n : ℕ) : k.row x z (n+1) = k.cell x z :: k.row x (z+1) n := rfl

theorem append (z : ℤ) (n m : ℕ) :
    k.row x z (n+m) = k.row x z n ++ k.row x (z+n) m := by
  induction n generalizing z with
  | zero => simp [nil]
  | succ n ih =>
    rw [Nat.succ_add,succ,ih,succ,List.cons_append,Nat.cast_succ,
      show z+1+n = z+((n:ℤ)+1) by omega]

theorem count (z : ℤ) (n : ℕ) : (k.row x z n).length = n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [succ,List.length_cons,ih]

theorem mem {z : ℤ} {n : ℕ} {v : Window} :
    v ∈ k.row x z n ↔ ∃ j, z ≤ j ∧ j < z+n ∧ k.cell x j = v := by
  induction n generalizing z with
  | zero =>
    simp only [nil,List.not_mem_nil,Nat.cast_zero,add_zero,false_iff]
    exact fun ⟨_,lo,hi,_⟩ => hi.not_ge lo
  | succ n ih =>
    rw [succ,List.mem_cons,ih,Nat.cast_succ]
    constructor
    · rintro (rfl | ⟨j,lo,hi,eq⟩)
      · exact ⟨z,le_rfl,by omega,rfl⟩
      · exact ⟨j,by omega,by omega,eq⟩
    · rintro ⟨j,lo,hi,rfl⟩
      rcases lo.eq_or_lt with rfl|lt
      · exact .inl rfl
      · exact .inr ⟨j,by omega,by omega,rfl⟩

theorem congr {y : Canvas} {z : ℤ} {n : ℕ}
    (same : ∀ j, z ≤ j → j < z+n → x j = y j) : k.row x z n = k.row y z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [succ,succ,cell,cell,same z le_rfl (by omega),ih (fun j lo hi =>
      same j (by omega) (by omega))]

theorem step (z : ℤ) : k.cut (z+1) =
    k.cut z + ((k z).span:ℤ) + ((k z).pad (k (z+1)) + 5:ℕ) := by
  have h := (k z).cost (k (z+1))
  rw [cut,cut,digitAt,digitAt,mul_add,mul_one]
  omega

theorem length (z : ℤ) (n : ℕ) :
    k.cut z + (Window.display (k.row x z n)).length = k.cut (z+n) := by
  induction n generalizing z with
  | zero => simp [nil,Window.display]
  | succ n ih =>
    rw [succ,Window.display,List.length_append,List.length_append,List.length_replicate,
      Atom.length,Nat.cast_add,Nat.cast_add,cell,Tile.window]
    simp only [Tile.raw]
    have step := k.step z
    have after := ih (z+1)
    rw [Nat.cast_succ n,show z+((n:ℤ)+1) = z+1+n by omega,← after]
    omega

end Gird

end

end Planar.Relay
