import Planar.RelayProgression

/-!
# Effective orders, including the unique input-dependent comparison
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

/-- The initial and returning cursor. -/
def home : Seat := ⟨.band .reflection,trivial⟩

/-- The last negative check, where a stop can be ordered. -/
def endSeat : Seat := ⟨.negative 0,Nat.zero_le _⟩

/-- Anticipation before a rise. -/
def riseSeat : Seat := ⟨.rise,trivial⟩

theorem order_test {g : Scale} {target k : ℕ} {s : Seat} {d : ℤ} {later : Bool} :
    Order g target s.val k d later ↔
      (Strike g s.val k d home.val ∧ later = false) ∨
      (Rest s.val k ∧ d = 0 ∧ later = false) ∨
      (s = riseSeat ∧ d = 0 ∧ later = true ∧ Eligible g (k+beat)) ∨
      (s = endSeat ∧ k = target ∧ d = -1 ∧ later = false) := by
  constructor
  · intro h
    obtain ⟨s,ok⟩ := s
    cases h with
    | dot hit => exact .inl ⟨hit,rfl⟩
    | wait rest => exact .inr (.inl ⟨rest,rfl,rfl⟩)
    | rise valid => exact .inr (.inr (.inl ⟨rfl,rfl,rfl,valid⟩))
    | stop => exact .inr (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))
  · rintro (⟨hit,rfl⟩|⟨wait,rfl,rfl⟩|⟨rfl,rfl,rfl,valid⟩|⟨rfl,rfl,rfl,rfl⟩)
    · exact .dot hit
    · exact .wait wait
    · exact .rise valid
    · exact .stop

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem literal (P : Prop) : PrimrecPred (fun _ : α => P) :=
  Primrec.primrecPred (const (decide P))

theorem orders {k u : α → ℕ} {s : α → Seat} (g : Scale) (v : Primrec u)
    (p : Primrec s) (a : Primrec k) (d : ℤ) (later : Bool) :
    PrimrecPred fun x => Order g (u x) (s x).val (k x) d later := by
  have valid : PrimrecPred fun x => Eligible g (k x + beat) :=
    finite_observation ((dial g).comp a) (fun _ _ same => eligible_eq (sync_add same _))
  have dot := (strike g p a d (const home)).and (literal (later = false))
  have wait := (waiting g p a).and (literal (d = 0 ∧ later = false))
  have rise := (Primrec.eq.comp p (const riseSeat)).and
    ((literal (d = 0)).and ((literal (later = true)).and valid))
  have stop := (Primrec.eq.comp p (const endSeat)).and
    ((Primrec.eq.comp a v).and (literal (d = -1 ∧ later = false)))
  exact (dot.or (wait.or (rise.or stop))).of_eq fun _ => order_test.symm

theorem ticked {r : α → Row} (p : Primrec r) :
    Primrec fun x => (unpack (r x)).elapsed+1 :=
  nat_add.comp (fst.comp (snd.comp p)) (const 1)

theorem ports {r : α → Row} (p : Primrec r) :
    Primrec fun x => (unpack (r x)).ports :=
  snd.comp (snd.comp (snd.comp p))

end Search

end

end Planar.Relay
