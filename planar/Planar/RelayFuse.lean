import Planar.RelayOverrun

/-!
# Replacing one switch in a shortened row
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

namespace Gird

variable (k : Gird) (x : Canvas)

/-- Initial window of a nonempty shortened row. -/
def tip (l : ℤ) (n : ℕ) :=
  if n = 0 then trimOne (k.cell x l) else k.cell x l

theorem tip_tail (l : ℤ) (n : ℕ) :
    ∃ t, k.strip x l n = k.tip x l n :: t := by
  cases n with
  | zero => exact ⟨[],by rw [strip_base,tip,if_pos rfl]⟩
  | succ n => exact ⟨_,by rw [strip_succ,tip,if_neg n.succ_ne_zero]⟩

theorem tip_flip {l : ℤ} {n i : ℕ} {b : Bool} (eq : k.tip x l n = switch i b) :
    k l = .button := by
  have front := congrArg Prod.fst eq
  have read : (k l).read (x l) = .button b := by
    cases n <;> exact front
  exact ((k l).flip _ read).1

theorem changed {l : ℤ} {n i : ℕ} {b : Bool} (eq : k.tip x l n = switch i b)
    (y : Canvas) : k.tip y l n = switch i (y l).press := by
  have same : (k.tip y l n).2 = (k.tip x l n).2 := by cases n <;> rfl
  rw [eq] at same
  refine Prod.ext ?_ same
  have cleared := k.tip_flip x eq
  have next : (k l).read (y l) = .button (y l).press := by rw [cleared]; rfl
  cases n <;> exact next

theorem strip_join (l : ℤ) (n d : ℕ) :
    k.strip x l (n+d) = k.row x l n ++ k.strip x (l+n) d := by
  rw [strip,strip,k.append,List.append_assoc,Nat.cast_add,add_assoc]

theorem switch_info {l : ℤ} {n i : ℕ} {b : Bool} {t h : List Window}
    (atButton : k.strip x l n = h++switch i b::t) :
    h.length ≤ n ∧ k.row x l h.length = h ∧
    k.tip x (l+h.length) (n-h.length) = switch i b := by
  have size := k.strip_count x l n
  rw [atButton,List.length_append,List.length_cons] at size
  have le : h.length ≤ n := by omega
  have sep := k.strip_join x l h.length (n-h.length)
  rw [Nat.add_sub_of_le le,atButton] at sep
  have eq := List.append_inj_right sep.symm (k.count x l _)
  obtain ⟨s,hs⟩ := k.tip_tail x (l+h.length) (n-h.length)
  have here := hs.symm.trans eq
  exact ⟨le,List.append_inj_left sep.symm (k.count x l _),(List.cons.inj here).1⟩

theorem altered {y : Canvas} {l : ℤ} {n i : ℕ} {b : Bool} {t h : List Window}
    (atButton : k.strip x l n = h++switch i b::t)
    (past : ∀ j, l ≤ j → j < l+h.length → y j = x j) :
    ∃ s, k.strip y l n = h++switch i (y (l+h.length)).press::s := by
  obtain ⟨le,earlier,atTip⟩ := k.switch_info x atButton
  obtain ⟨t',next⟩ := k.tip_tail y (l+h.length) (n-h.length)
  rw [k.changed x atTip y] at next
  have split := k.strip_join y l h.length (n-h.length)
  rw [Nat.add_sub_of_le le,k.congr y past,earlier,next] at split
  exact ⟨t',split⟩

end Gird

end

end Planar.Relay
