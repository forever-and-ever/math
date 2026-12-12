import Planar.Cards

/-!
# One instruction of the universal machine

The exponents of two and three are counters. The exponent of five
counts beats, including beats devoted only to writing the next label.
A six-residue check on the eighteenth beat certifies a zero branch.
-/

namespace Planar.Drum
open Mortality SourceMachine
open Mortality.OneCounter (primeClock primeClock_succ_zero primeClock_succ_one primeClock_pos)

/-- The arithmetic prefix has gain c, followed by multiplication by 5/(2+b).
The test field z is zero for no test, otherwise one plus the residue. -/
inductive Rule (s : Nat) : Nat → Nat → Nat → Nat → Prop
  | riseLeft {t} (edge : u2At s=some (.inc .zero t)) : Rule s t 4 0 0
  | riseRight {t} (edge : u2At s=some (.inc .one t)) : Rule s t 9 1 0
  | fallLeft {t q} (edge : u2At s=some (.dec .zero t q)) : Rule s t 1 0 0
  | fallRight {t q} (edge : u2At s=some (.dec .one t q)) : Rule s t 1 1 0
  | leftEmpty {t q j} (edge : u2At s=some (.dec .zero q t))
      (live : j<6) (odd : j%2≠0) : Rule s t 2 0 (j+1)
  | rightEmpty {t q j} (edge : u2At s=some (.dec .one q t))
      (live : j<6) (free : j%3≠0) : Rule s t 2 0 (j+1)
  | finish (halt : s=278) : Rule s 278 2 0 0

/-- The gate is just before the final clock tick. -/
def Check (y z : Nat) : Prop := z=0 ∨ z=y%6+1

/-- The data represented by a source configuration after k beats. -/
def data (q : Configuration) (k : Nat) := primeClock q.counterZero q.counterOne k

/-- A reachable configuration with a freely recorded clock. -/
def Sim (n s y : Nat) : Prop :=
  ∃ u v k, Reaches u2Step (initialConfiguration n) ⟨s,u,v⟩ ∧ y=primeClock u v k

variable {n s t c b z y g : Nat}

theorem Rule.bounds (r : Rule s t c b z) :
    (c=1 ∨ c=2 ∨ c=4 ∨ c=9) ∧ b≤1 ∧ z≤6 := by
  cases r <;> omega

theorem Rule.bit (r : Rule s t c b z) : b≤1 := r.bounds.2.1

theorem Sim.pos (h : Sim n s y) : 0<y := by
  obtain ⟨u,v,k,_,rfl⟩ := h
  exact primeClock_pos u v k

theorem Sim.halt (h : Sim n 278 y) : U2Halts n := by
  obtain ⟨u,v,_,run,_⟩ := h
  exact ⟨u,v,run⟩

private theorem left_zero (v k : Nat) : primeClock 0 v k%2=1 := by
  rw [← OneCounter.primeCode_add_one]
  have := OneCounter.primeCode_zero_mod_two v k
  omega

private theorem right_zero (u k : Nat) : primeClock u 0 k%3≠0 := by
  rw [← OneCounter.primeCode_add_one]
  have := OneCounter.primeCode_zero_one_mod_three u k
  omega

theorem clock (u v k i : Nat) : primeClock u v (k+i) = 5^i*primeClock u v k := by
  unfold primeClock
  rw [pow_add]
  ring

private theorem mark (g : Nat) : (5^18*g)%6=g%6 := by
  rw [Nat.mul_mod,show 5^18%6=1 by decide,one_mul,Nat.mod_mod]

private theorem gated {g y j d : Nat} (bill : 2*g=5^18*(2*y))
    (test : j+1=0 ∨ j+1=g%6+1) (live : j%d≠0) : (y%6)%d≠0 := by
  have size : g=5^18*y := Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    (bill.trans (Nat.mul_left_comm _ _ _))
  rw [size,mark] at test
  rw [show y%6=j by omega]
  exact live

private theorem needed {g y d : Nat} (bill : d*g=5^18*(1*y))
    (which : d=2 ∨ d=3) : d ∣ y := by
  rw [one_mul] at bill
  have unit : Nat.Coprime d (5^18) := by rcases which with rfl|rfl <;> decide
  exact unit.dvd_of_dvd_mul_left ⟨g,bill.symm⟩

theorem follow (prior : Sim n s y) (r : Rule s t c b z)
    (bill : (2+b)*g = 5^18*(c*y)) (check : Check g z) : Sim n t (5*g) := by
  obtain ⟨u,v,k,run,rfl⟩ := prior
  unfold Check at check
  cases r with
  | riseLeft edge =>
    clear check
    refine ⟨u+1,v,k+19,.tail run ?_,?_⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [clock,primeClock_succ_zero]; omega
  | riseRight edge =>
    clear check
    refine ⟨u,v+1,k+19,.tail run ?_,?_⟩
    · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
    · rw [clock,primeClock_succ_one]; omega
  | fallLeft edge =>
    cases u with
    | zero =>
      have bad := Nat.mod_eq_zero_of_dvd (needed bill (.inl rfl))
      exact False.elim (Nat.one_ne_zero ((left_zero v k).symm.trans bad))
    | succ u =>
      refine ⟨u,v,k+19,.tail run ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [primeClock_succ_zero] at bill
        rw [clock]; omega
  | fallRight edge =>
    cases v with
    | zero =>
      exact False.elim (right_zero u k (Nat.mod_eq_zero_of_dvd (needed bill (.inr rfl))))
    | succ v =>
      refine ⟨u,v,k+19,.tail run ?_,?_⟩
      · simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter,Configuration.setCounter]
      · rw [primeClock_succ_one] at bill
        rw [clock]; omega
  | leftEmpty edge low odd =>
    cases u with
    | zero =>
      clear check odd low
      refine ⟨0,v,k+19,.tail run ?_,by rw [clock]; omega⟩
      simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
    | succ u =>
      have bad := gated bill check odd
      rw [primeClock_succ_zero,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6),Nat.mul_mod_right] at bad
      exact (bad rfl).elim
  | rightEmpty edge low free =>
    cases v with
    | zero =>
      clear check free low
      refine ⟨u,0,k+19,.tail run ?_,by rw [clock]; omega⟩
      simp [u2Step,edge,execute,Configuration.setState,Configuration.readCounter]
    | succ v =>
      have bad := gated bill check free
      rw [primeClock_succ_one,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6),Nat.mul_mod_right] at bad
      exact (bad rfl).elim
  | finish halt => exact ⟨u,v,k+19,halt ▸ run,by rw [clock]; omega⟩

theorem program {q p : Configuration} (step : u2Step q=some p) (k : Nat) :
    ∃ c b z g, Rule q.state p.state c b z ∧ (2+b)*g=5^18*(c*data q k) ∧
      Check g z ∧ 5*g=data p (k+19) := by
  obtain ⟨s,u,v⟩ := q
  unfold u2Step at step
  cases edge : u2At s with
  | none => simp [edge] at step
  | some op =>
    have fire : execute op ⟨s,u,v⟩=some p := by simpa [edge] using step
    cases op with
    | halt => contradiction
    | inc side t =>
      cases side with
      | zero =>
        obtain rfl : p=⟨t,u+1,v⟩ := (Option.some.inj fire).symm
        refine ⟨4,0,0,5^18*(2*primeClock u v k),.riseLeft edge,by simp only [data]; ring,.inl rfl,?_⟩
        simp only [data,clock,primeClock_succ_zero]; ring
      | one =>
        obtain rfl : p=⟨t,u,v+1⟩ := (Option.some.inj fire).symm
        refine ⟨9,1,0,5^18*(3*primeClock u v k),.riseRight edge,by simp only [data]; ring,.inl rfl,?_⟩
        simp only [data,clock,primeClock_succ_one]; ring
    | dec side t j =>
      cases side with
      | zero =>
        cases u with
        | zero =>
          obtain rfl : p=⟨j,0,v⟩ := (Option.some.inj fire).symm
          have := left_zero v k
          let g := 5^18*primeClock 0 v k
          refine ⟨2,0,g%6+1,g,.leftEmpty edge (Nat.mod_lt _ (by decide))
            (by unfold g; rw [mark,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6),this]; decide),?_,.inr rfl,?_⟩
          · unfold g; simp only [data]; ring
          · unfold g; simp only [data,clock]; ring
        | succ u =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj fire).symm
          refine ⟨1,0,0,5^18*primeClock u v k,.fallLeft edge,?_,.inl rfl,?_⟩
          · simp only [data,primeClock_succ_zero]; ring
          · simp only [data,clock]; ring
      | one =>
        cases v with
        | zero =>
          obtain rfl : p=⟨j,u,0⟩ := (Option.some.inj fire).symm
          have := right_zero u k
          let g := 5^18*primeClock u 0 k
          refine ⟨2,0,g%6+1,g,.rightEmpty edge (Nat.mod_lt _ (by decide))
            (by unfold g; rw [mark,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]; exact this),?_,.inr rfl,?_⟩
          · unfold g; simp only [data]; ring
          · unfold g; simp only [data,clock]; ring
        | succ v =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj fire).symm
          refine ⟨1,1,0,5^18*primeClock u v k,.fallRight edge,?_,.inl rfl,?_⟩
          · simp only [data,primeClock_succ_one]; ring
          · simp only [data,clock]; ring

end Planar.Drum
