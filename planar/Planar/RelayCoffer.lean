import Planar.RelaySlice

/-!
# The digit balance of a row of complete cells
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

open HeptagonalRelay

namespace Gird

variable (m : Rig) (k : Gird) (x : Canvas) (b : ℤ → ℤ)

/-- Cost of the compulsory frame activations only. -/
def duty (z : ℤ) : ℚ := lamp (k z = .frame)

/-- Cost of the optional write at a cell. -/
def fee (x : Canvas) (z : ℤ) : ℚ := lamp ((x z).press = true)

/-- The settled row without its right-hand continuation. -/
def price (z : ℤ) (n : ℕ) :=
  m.r^(k.cut z)*pack m.q (Window.display (k.row x z n)) 0

/-- The writes of that row, in absolute coordinates. -/
def fees (z : ℤ) (n : ℕ) :=
  m.r^(k.cut z)*Window.writes m.r (k.row x z n)

theorem centre (z : ℤ) : m.r^(k.cut z) * m.r^(k z).lead = m.block^z := by
  rw [← zpow_natCast m.r (k z).lead,← zpow_add₀ m.r_ne,cut,sub_add_cancel,m.block_at]

theorem move (z : ℤ) :
    m.r^(k.cut z) * m.r^((k z).span + ((k z).pad (k (z+1)) + 5)) =
      m.r^(k.cut (z+1)) := by
  rw [← zpow_natCast m.r,← zpow_add₀ m.r_ne,Nat.cast_add,← add_assoc,k.step]

theorem fees_step (z : ℤ) (n : ℕ) (ok : (k z).Allowed (x z)) :
    k.fees m x z (n+1) =
      m.block^z * (k.duty z + fee x z) + k.fees m x (z+1) n := by
  rw [fees,succ,Window.writes,cell,Tile.window]
  simp only [Tile.raw,Tile.press m _ _ ok,mul_add]
  rw [fees,← k.centre m z,← k.move m z,duty,fee]
  ring

theorem charge (z : ℤ) (n : ℕ) (ok : ∀ j, z ≤ j → j < z+n → (k j).Allowed (x j)) :
    k.fees m x z n = portion m.block k.duty z n + portion m.block (fee x) z n := by
  induction n generalizing z with
  | zero => simp [fees,nil,Window.writes,portion.zero]
  | succ n ih =>
    rw [k.fees_step m x z n (ok z le_rfl (by omega)),
      ih (z+1) (fun j lo hi => ok j (by omega) (by omega)),
      portion.succ,portion.succ,mul_add]
    abel

theorem price_step (z : ℤ) (n : ℕ) :
    k.price m x z (n+1) =
    m.r^(k.cut z) * pack m.q ((k z).read (x z)).settled
      (pack m.q (List.replicate ((k z).pad (k (z+1))+5) 1) 0) +
      k.price m x (z+1) n := by
  let l := ((k z).read (x z)).settled ++ List.replicate ((k z).pad (k (z+1))+5) (1:ℤ)
  have len : l.length = (k z).span + ((k z).pad (k (z+1))+5) := by
    unfold l
    rw [List.length_append,List.length_replicate,Atom.length,Tile.raw]
  rw [price,succ,Window.display,cell,Tile.window,pack_append]
  change m.r^(k.cut z)*pack m.q l _ = _
  rw [Tile.extend,len,mul_add,← mul_assoc,← Rig.r,k.move]
  rw [price]
  unfold l
  rw [pack_append]

theorem balance (z : ℤ) (n : ℕ)
    (bg : ∀ j, (k j).Allowed (bare (b j)))
    (ok : ∀ j, z ≤ j → j < z+n → (k j).Allowed (x j)) :
    k.price m x z n = k.price m (bare ∘ b) z n +
      portion m.block (fun j => (x j).value m (b j)) z n := by
  induction n generalizing z with
  | zero => rw [portion.zero,add_zero]; rfl
  | succ n ih =>
    rw [k.price_step,k.price_step,Tile.settle m _ _ _ (ok z le_rfl (by omega)) (bg z),
      ih (z+1) (fun j lo hi => ok j (by omega) (by omega)),portion.succ,
      Function.comp_apply,← k.centre m z]
    ring

end Gird

end

end Planar.Relay
