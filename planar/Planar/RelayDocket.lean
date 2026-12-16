import Planar.RelayPanel
import Planar.RelayWheel

/-!
# Finite control at the splice between two ticks

A row may stand for arbitrarily many elapsed times. In addition to
the clock of the fixed grammar keep a counter saturated one past
the terminal address. It is the only input-dependent length test.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- A finite record sufficient for strikes and all orders, including
a stop at the specified input. -/
def stamp (g : Scale) (target n : ℕ) : g.Clock × Fin (target+2) :=
  (g.dial n,⟨min n (target+1),by omega⟩)

deriving instance DecidableEq for Cursor

variable {g : Scale} {target j k : ℕ} {s t : Cursor} {d : ℤ} {later : Bool}

theorem stamp.next (eq : stamp g target j = stamp g target k) :
    stamp g target (j+1) = stamp g target (k+1) := by
  simp only [stamp,Prod.mk.injEq,Fin.mk.injEq] at eq ⊢
  exact ⟨sync eq.1,by omega⟩

theorem stamp.hit (eq : stamp g target j = stamp g target k) :
    j = target ↔ k = target := by
  have h := congrArg (fun x => x.2.val) eq
  change min j (target+1) = min k (target+1) at h
  omega

theorem stamp.strike (eq : stamp g target j = stamp g target k) :
    Strike g s j d t ↔ Strike g s k d t :=
  strike_eq (congrArg Prod.fst eq)

theorem stamp.order (eq : stamp g target j = stamp g target k)
    (o : Order g target s j d later) : Order g target s k d later := by
  have same : g.dial j = g.dial k := congrArg Prod.fst eq
  cases o with
  | dot hit => exact .dot ((stamp.strike eq).mp hit)
  | wait time => exact .wait ((rest_eq same).mp time)
  | rise valid => exact .rise ((eligible_eq (sync_add same beat)).mp valid)
  | stop =>
    rw [(stamp.hit eq).mp rfl]
    exact .stop

theorem Order.positive (o : Order g target s j d later) (pos : 0 < target) : 0 < j := by
  cases o with
  | dot hit => exact hit.2.1
  | wait time => exact time.1
  | rise valid =>
    have h := (seed_high g).trans_le valid.ready
    omega
  | stop => exact pos

/-- A finite set of possible physical states for one logical position.
The inset counts the physical digits still unread before the boundary. -/
structure Docket where
  /-- Instruction governing the next pulse or gate. -/
  cursor : Cursor
  /-- Representative of the elapsed-time stamp. -/
  elapsed : ℕ
  /-- Number of unread digits preceding the nominal tick. -/
  inset : ℕ
  /-- Possible physical coordinates as functions of the unread data. -/
  ports : List Beam

/-- The unique initial coordinate. Every reflection erases control. -/
def root (m : Rig) : Docket := ⟨.band .reflection,0,0,[Beam.source m]⟩

/-- The elapsed time may be represented by another time with the same stamp. -/
def Serves (g : Scale) (target : ℕ) (a : Docket) (s : Cursor) (n : ℕ) :=
  a.cursor = s ∧ stamp g target a.elapsed = stamp g target n

theorem Serves.pass {a : Docket} {n : ℕ} (h : Serves g target a s n)
    (same : stamp g target n = stamp g target k) : Serves g target a s k :=
  ⟨h.1,h.2.trans same⟩

theorem root_serves (m : Rig) (g : Scale) (target : ℕ) :
    Serves g target (root m) (.band .reflection) 0 := ⟨rfl,rfl⟩

end Planar.Relay
