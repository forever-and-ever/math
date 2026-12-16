import Planar.RelayPatrol
import Planar.RelayFare

/-!
# Finite verification in place of unbounded gaps

The two tables may differ. Soundness only needs to follow physical
continuations. Funding only needs to realize a prescribed legal plan.
Neither table needs to agree on a unique future for a given pulse.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {g : Scale} {target n j k : ℕ} {s t : Cursor} {d : ℤ}
  {v : ℚ} {later : Bool} {table : List Docket} {a : Docket}

namespace Funding

variable (f : Funding m g target table)
include f

private theorem delay (mem : a ∈ table) (atTime : Serves g target a s n)
    (k : ℕ) : ∃ b ∈ table, Serves g target b s (n+k) ∧
      ∀ j v, Fare.Paid m b j v → Fare.Paid m a (k+j) (m.Z^k*v) := by
  induction k generalizing a n with
  | zero =>
    refine ⟨a,mem,atTime,fun j v h => ?_⟩
    rwa [pow_zero,one_mul,zero_add]
  | succ k ih =>
    obtain ⟨b,inBook,served,link⟩ := f.wait a mem
    have next := served.pass (stamp.next atTime.2)
    rw [atTime.1] at next
    obtain ⟨c,page,land,pay⟩ := ih inBook next
    rw [show n+(k+1) = n+1+k by omega]
    refine ⟨c,page,land,fun j v h => ?_⟩
    rw [show k+1+j = k+j+1 by omega,pow_succ',mul_assoc]
    exact link.blank (pay j v h)

private theorem finalTick (pos : 0 < target) (mem : a ∈ table) (served : Serves g target a s 0)
    (ord : Order g target s j d later) : Fare.Paid m a j (m.Z^j*(d+forecast m.clock later)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ord.positive pos).ne'
  obtain ⟨b,page,land,pay⟩ := f.delay mem served k
  rw [zero_add] at land
  rw [← land.1] at ord
  have last := f.endAt b page d later (stamp.order (stamp.next land.2.symm) ord)
  rw [pow_succ,mul_assoc]
  exact pay 1 _ last

private theorem pulse (mem : a ∈ table) (served : Serves g target a s 0)
    (hit : Strike g s j d t) (ne : t ≠ .band .reflection)
    (next : ∀ {b}, b ∈ table → Serves g target b t 0 → Fare.Paid m b k v) :
    Fare.Paid m a (j+k) (m.Z^j*(d+v)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hit.2.1.ne'
  obtain ⟨b,page,land,pay⟩ := f.delay mem served i
  rw [zero_add] at land
  rw [← land.1] at hit
  have strike := (stamp.strike (stamp.next land.2)).mpr hit
  obtain ⟨c,openAt,start,link⟩ := f.move b page d t strike ne
  rw [pow_succ,mul_assoc,show i+1+k = i+(k+1) by omega]
  exact pay _ _ (link.extend (next openAt start))

theorem phrase (pos : 0 < target) (plan : Phrase g m.clock target s k v)
    (mem : a ∈ table) (served : Serves g target a s 0) : Fare.Paid m a k v := by
  induction plan generalizing a with
  | last ord => exact f.finalTick pos mem served ord
  | read hit ne _ ih => exact f.pulse mem served hit ne ih

theorem casting (pos : 0 < target) : Casting m g target where
  launch := f.launch
  plans plan := (f.phrase pos plan f.opening (root_serves ..)).balance
  finish := f.finish

end Funding

/-- Local covers and local word payments suffice for unrestricted
mortality of the physical pair, with no bound on the size of a witness. -/
theorem splice {i : ℕ} {other : List Docket}
    (read : Patrol m g (g.addr (g.input i)) table)
    (pay : Funding m g (g.addr (g.input i)) other) :
    m.dead ↔ Mortality.SourceMachine.U2Halts i :=
  physical read.layout (pay.casting ((Nat.zero_le _).trans_lt (g.deep _)))

end Planar.Relay
