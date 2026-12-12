import Planar.Base

/-!
# Transporting a complete counter configuration in one exponent

The load is 2^u 3^v 55^k. Each pass consumes the load in groups of
one, two or three. The return trip multiplies by five; the outward trip
supplies eleven times the requested counter update. A zero test counts
groups of one modulo the prime being tested.
-/

namespace Planar.Shuttle
open Mortality.SourceMachine

/-- Six possible branches, including the two outcomes of each decrement. -/
inductive Task
  | raiseTwo | raiseThree | takeTwo | takeThree | testTwo | testThree
  deriving DecidableEq

namespace Task

/-- How much input a full group consumes. -/
def quota : Task → Nat
  | takeTwo => 2
  | takeThree => 3
  | _ => 1

/-- How much output the group makes before the return trip. -/
def gain : Task → Nat
  | raiseTwo => 22
  | raiseThree => 33
  | _ => 11

/-- Modulus for counting full groups on a zero branch. -/
def cycle : Task → Nat
  | testTwo => 2
  | testThree => 3
  | _ => 1

/-- Ordinary branches need whole groups; a test also needs a nonzero remainder. -/
def accepts (r : Task) (i : Nat) := r.cycle=1 ∨ i%r.cycle≠0

end Task

/-- The branch table, without counter tests. -/
inductive Order (s : Nat) : Task → Nat → Prop
  | raiseTwo {t} (edge : u2At s=some (.inc .zero t)) : Order s .raiseTwo t
  | raiseThree {t} (edge : u2At s=some (.inc .one t)) : Order s .raiseThree t
  | takeTwo {t z} (edge : u2At s=some (.dec .zero t z)) : Order s .takeTwo t
  | takeThree {t z} (edge : u2At s=some (.dec .one t z)) : Order s .takeThree t
  | testTwo {t z} (edge : u2At s=some (.dec .zero z t)) : Order s .testTwo t
  | testThree {t z} (edge : u2At s=some (.dec .one z t)) : Order s .testThree t

/-- The first two prime exponents store the counters. The clock is coprime to six. -/
def load (u v k : Nat) := 2^u*3^v*55^k

/-- Every active load comes with a run of the source machine. -/
def Active (n s x : Nat) :=
  ∃ u v k, Reaches u2Step (initialConfiguration n) ⟨s,u,v⟩ ∧ x=load u v k

theorem load_pos (u v k : Nat) : 0<load u v k := by unfold load; positivity

theorem load_left (u v k : Nat) : load (u+1) v k=2*load u v k := by
  unfold load; rw [pow_succ]; ring

theorem load_right (u v k : Nat) : load u (v+1) k=3*load u v k := by
  unfold load; rw [pow_succ]; ring

theorem tick (u v k : Nat) : load u v (k+1)=55*load u v k := by
  unfold load; rw [pow_succ]; ring

theorem free_left (v k : Nat) : load 0 v k%2≠0 := by
  have h : Nat.Coprime 2 (3^v*55^k) :=
    ((by decide : Nat.Coprime 2 3).pow_right v).mul_right
      ((by decide : Nat.Coprime 2 55).pow_right k)
  simp only [load,pow_zero,one_mul]
  exact fun z => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (dvd_refl _)
    (Nat.dvd_of_mod_eq_zero z) h

theorem free_right (u k : Nat) : load u 0 k%3≠0 := by
  have h : Nat.Coprime 3 (2^u*55^k) :=
    ((by decide : Nat.Coprime 3 2).pow_right u).mul_right
      ((by decide : Nat.Coprime 3 55).pow_right k)
  simp only [load,pow_zero,mul_one]
  exact fun z => Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (dvd_refl _)
    (Nat.dvd_of_mod_eq_zero z) h

variable {n s t x i : Nat} {r : Task}

theorem Active.start (n : Nat) : Active n 1 (2^n) :=
  ⟨n,0,0,.refl _,by simp [load]⟩

theorem Active.halt (run : Active n 278 x) : U2Halts n := by
  obtain ⟨u,v,_,h,_⟩ := run
  exact ⟨u,v,h⟩

theorem Active.step (run : Active n s x) (order : Order s r t)
    (bill : x=r.quota*i) (ok : r.accepts i) : Active n t (5*(r.gain*i)) := by
  obtain ⟨u,v,k,h,rfl⟩ := run
  cases order with
  | raiseTwo edge =>
    refine ⟨u+1,v,k+1,.tail h ?_,?_⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [tick,load_left]; simp only [Task.quota,Task.gain] at bill ⊢; omega
  | raiseThree edge =>
    refine ⟨u,v+1,k+1,.tail h ?_,?_⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [tick,load_right]; simp only [Task.quota,Task.gain] at bill ⊢; omega
  | takeTwo edge =>
    cases u with
    | zero => have := free_left v k; change load 0 v k=2*i at bill; omega
    | succ u =>
      refine ⟨u,v,k+1,.tail h ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [tick]; rw [load_left] at bill; simp only [Task.quota,Task.gain] at bill ⊢; omega
  | takeThree edge =>
    cases v with
    | zero => have := free_right u k; change load u 0 k=3*i at bill; omega
    | succ v =>
      refine ⟨u,v,k+1,.tail h ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [tick]; rw [load_right] at bill; simp only [Task.quota,Task.gain] at bill ⊢; omega
  | testTwo edge =>
    have hi : i%2≠0 := ok.resolve_left (by decide)
    change load u v k=1*i at bill
    cases u with
    | zero =>
      refine ⟨0,v,k+1,.tail h ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
      · rw [tick]; change 5*(11*i)=_; omega
    | succ u => rw [load_left] at bill; omega
  | testThree edge =>
    have hi : i%3≠0 := ok.resolve_left (by decide)
    change load u v k=1*i at bill
    cases v with
    | zero =>
      refine ⟨u,0,k+1,.tail h ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
      · rw [tick]; change 5*(11*i)=_; omega
    | succ v => rw [load_right] at bill; omega

end Planar.Shuttle
