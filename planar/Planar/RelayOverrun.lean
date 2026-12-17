import Planar.RelayRatchet

/-!
# Cut five spacer digits before the next atom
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

open Beam

/-- Remove the final five spacer digits. -/
def trimOne (w : Window) : Window := (w.1,w.2-5)

/-- The five spacer ones kept at the exit of a row. -/
def fringe (m : Rig) (x : Beam) := spacer m 0 x

namespace Window

variable {m : Rig} {x : Beam}

theorem trimmed (w : Window) (extra : 5 ≤ w.2) (x : Beam) :
    point m (trimOne w) (fringe m x) = point m w x := by
  unfold point trimOne fringe spacer
  rw [← prepend_append,← List.replicate_add]
  have eq : w.2-5+5+(0+5) = w.2+5 := by omega
  simp only [eq]

theorem bounded_fringe {l : List Window} (space : Room m) (paid : Paid m x)
    (size : ∀ w ∈ l, Atom.Sized m w.1) (inner : ∀ w ∈ l.tail, w.1.Interior) :
    Bounded m l (fringe m x) := by
  have fifth := paid.digit (space.bit (d := 1) (.inr rfl))
  have spare : EdgeBack m (fringe m x) :=
    ⟨1,1,1,1,_,by decide,m.account.one,m.account.one,m.account.one,
      m.account.one,by simp [Safe],fifth,by rw [fringe,spacer,← prepend_append]; rfl⟩
  exact ⟨paid.ones space 5,spare,size,inner⟩

theorem unpad {leave gate : Beam → Prop} (tail : Panel m leave gate false x)
    (edge : EdgeBack m x) : Panel m leave gate false (fringe m x) :=
  Panel.ones (k := 4) edge tail

end Window

namespace Gird

variable (k : Gird) (x : Canvas)

/-- Take n+1 windows, shortening only the last one. -/
def strip (l : ℤ) (n : ℕ) : List Window :=
  k.row x l n ++ [trimOne (k.cell x (l+n))]

theorem strip_count (l : ℤ) (n : ℕ) : (k.strip x l n).length = n+1 := by
  simp [strip,count]

theorem strip_base (l : ℤ) : k.strip x l 0 = [trimOne (k.cell x l)] := by
  simp [strip,nil]

theorem strip_succ (l : ℤ) (n : ℕ) :
    k.strip x l (n+1) = k.cell x l :: k.strip x (l+1) n := by
  rw [strip,strip,succ,List.cons_append,show l+((n+1:ℕ):ℤ) = l+1+n by omega]

theorem strip_full (l : ℤ) (n : ℕ) (m : Rig) (y : Beam) :
    Window.roll m (k.strip x l n) (fringe m y) =
    Window.roll m (k.row x l (n+1)) y := by
  have enough : 5 ≤ (k.cell x (l+n)).2 := by
    have pad (a b : Tile) : 5 ≤ a.pad b := by cases a <;> cases b <;> decide
    exact pad _ _
  rw [strip,append,Window.roll_append,Window.roll_append]
  exact congrArg (Window.roll m (k.row x l n)) (Window.trimmed (m := m) _ enough y)

theorem strip_all {l : ℤ} {n : ℕ} (P : Atom → Prop) :
    (∀ w ∈ k.strip x l n, P w.1) ↔ ∀ w ∈ k.row x l (n+1), P w.1 := by
  rw [strip,append]
  simp only [Gird.succ,Gird.nil,List.forall_mem_append,List.forall_mem_cons,trimOne]

theorem strip_rest {l : ℤ} {n : ℕ} (P : Atom → Prop)
    (ok : ∀ z, l < z → z < l+(n:ℤ)+1 → P ((k z).read (x z))) :
    ∀ w ∈ (k.strip x l n).tail, P w.1 := by
  cases n with
  | zero => simp [strip_base]
  | succ n =>
    rw [strip_succ,List.tail_cons,k.strip_all x P]
    intro w h
    obtain ⟨z,lo,hi,rfl⟩ := (k.mem x).mp h
    exact ok z (by omega) (by omega)

end Gird

end

end Planar.Relay
