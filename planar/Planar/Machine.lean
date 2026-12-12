import Planar.Cards

/-!
# Counter updates without a hold instruction

Each header increments or decrements a counter. A zero branch increments
the left counter, then a private label subtracts it. Positions 512+t are
reserved for this return to t. At the gate the data are six times the
updated value; the closing UV removes that factor.
-/

namespace Planar.Drum
open Mortality SourceMachine
open Mortality.OneCounter (primeClock primeClock_succ_zero primeClock_succ_one)

/-- A header has gain c followed by multiplication by 5/(2+b).
A nonzero test field encodes the residue 6(z−1) modulo 72. -/
inductive Rule (s : Nat) : Nat → Nat → Nat → Nat → Prop
  | riseLeft {t} (edge : u2At s=some (.inc .zero t)) : Rule s t 36 1 0
  | riseRight {t} (edge : u2At s=some (.inc .one t)) : Rule s t 36 0 0
  | fallLeft {t q j} (edge : u2At s=some (.dec .zero t q)) (low : j<12) : Rule s t 6 0 (j+1)
  | fallRight {t q j} (edge : u2At s=some (.dec .one t q)) (low : j<12) : Rule s t 6 1 (j+1)
  | leftEmpty {t q j} (edge : u2At s=some (.dec .zero q t))
      (low : j<12) (odd : j%4≠0) : Rule s (512+t) 36 1 (j+1)
  | rightEmpty {t q j} (edge : u2At s=some (.dec .one q t))
      (low : j<12) (free : j%3≠0) : Rule s (512+t) 36 1 (j+1)
  | restore {t} (whereAt : s=512+t) : Rule s t 6 0 0
  | finish (halt : s=278) : Rule s 790 36 1 0

/-- A zero field is unconditional. -/
def Check (y z : Nat) : Prop := z=0 ∨ y%72=6*(z-1)

/-- The data represented by a source configuration after k factors of five. -/
def data (q : Configuration) (k : Nat) := primeClock q.counterZero q.counterOne k

/-- At a label of the machine itself. -/
def Active (n s y : Nat) : Prop :=
  ∃ u v k, Reaches u2Step (initialConfiguration n) ⟨s,u,v⟩ ∧ y=primeClock u v k

/-- At an ordinary label, or at a private return with a pending division by two. -/
def Sim (n s y : Nat) : Prop :=
  Active n s y ∨ ∃ t x, s=512+t ∧ y=2*x ∧ Active n t x

variable {n s t c b z y g : Nat}

theorem Rule.bounds (r : Rule s t c b z) : (c=6 ∨ c=36) ∧ b≤1 ∧ z≤12 := by
  cases r <;> omega

theorem Rule.bit (r : Rule s t c b z) : b≤1 := r.bounds.2.1

theorem Active.small (h : Active n s y) : s≤278 := by
  obtain ⟨_,_,_,run,_⟩ := h
  exact (u2Run_state_bounds run le_rfl (by decide : 1≤278)).2

theorem Sim.active (h : Sim n s y) (bound : s≤278) : Active n s y := by
  rcases h with raw|⟨_,_,eq,_⟩
  · exact raw
  · omega

theorem Sim.read (h : Sim n s y) {op : RawInstruction} (edge : u2At s=some op) :
    Active n s y := h.active (u2At_state_bounds edge).2

theorem Sim.halt (h : Sim n 790 y) : U2Halts n := by
  rcases h with raw|⟨j,_,last,_,u,v,_,run,_⟩
  · have := raw.small; omega
  · obtain rfl : j=278 := by omega
    exact ⟨u,v,run⟩

theorem left_zero (v k : Nat) : primeClock 0 v k%2=1 := by
  rw [← OneCounter.primeCode_add_one]
  have := OneCounter.primeCode_zero_mod_two v k
  omega

theorem right_zero (u k : Nat) : primeClock u 0 k%3≠0 := by
  rw [← OneCounter.primeCode_add_one]
  have := OneCounter.primeCode_zero_one_mod_three u k
  omega

theorem clock (u v k i : Nat) : primeClock u v (k+i) = 5^i*primeClock u v k := by
  unfold primeClock
  rw [pow_add]
  ring

theorem follow (prior : Sim n s y) (r : Rule s t c b z)
    (bill : (2+b)*g=5^35*(c*y)) (check : Check g z) :
    ∃ x, g=6*x ∧ Sim n t (25*x) := by
  unfold Check at check
  cases r with
  | riseLeft edge =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    refine ⟨5^35*(2*primeClock u v k),by omega,.inl ⟨u+1,v,k+37,.tail run ?_,?_⟩⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [clock,primeClock_succ_zero]; omega
  | fallLeft edge low =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    cases u with
    | zero => have := left_zero v k; omega
    | succ u =>
      rw [primeClock_succ_zero] at bill
      refine ⟨5^35*primeClock u v k,by omega,.inl ⟨u,v,k+37,.tail run ?_,?_⟩⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [clock]; omega
  | leftEmpty edge low free =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    cases u with
    | zero =>
      refine ⟨5^35*(2*primeClock 0 v k),by omega,.inr
        ⟨_,5^37*primeClock 0 v k,rfl,by omega,0,v,k+37,.tail run ?_,by rw [clock]⟩⟩
      simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
    | succ u => rw [primeClock_succ_zero] at bill; omega
  | riseRight edge =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    refine ⟨5^35*(3*primeClock u v k),by omega,.inl ⟨u,v+1,k+37,.tail run ?_,?_⟩⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [clock,primeClock_succ_one]; omega
  | fallRight edge low =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    cases v with
    | zero => have := right_zero u k; omega
    | succ v =>
      rw [primeClock_succ_one] at bill
      refine ⟨5^35*primeClock u v k,by omega,.inl ⟨u,v,k+37,.tail run ?_,?_⟩⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [clock]; omega
  | rightEmpty edge low free =>
    obtain ⟨u,v,k,run,rfl⟩ := prior.read edge
    cases v with
    | zero =>
      refine ⟨5^35*(2*primeClock u 0 k),by omega,.inr
        ⟨_,5^37*primeClock u 0 k,rfl,by omega,u,0,k+37,.tail run ?_,by rw [clock]⟩⟩
      simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
    | succ v => rw [primeClock_succ_one] at bill; omega
  | restore whereAt =>
    rcases prior with raw|⟨q,w,idAt,eq,u,v,k,run,rfl⟩
    · have := raw.small; omega
    · obtain rfl : q=t := by omega
      exact ⟨5^35*primeClock u v k,by omega,.inl ⟨u,v,k+37,run,by rw [clock]; omega⟩⟩
  | finish halt =>
    subst s
    obtain ⟨u,v,k,run,rfl⟩ := prior.active le_rfl
    exact ⟨5^35*(2*primeClock u v k),by omega,
      .inr ⟨278,5^37*primeClock u v k,rfl,by omega,u,v,k+37,run,by rw [clock]⟩⟩

end Planar.Drum
