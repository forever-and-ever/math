import Planar.ScanLoad
import Planar.Sweep

/-! # Compiling U2 into transfers -/

namespace Planar.Shuttle
open Mortality SourceMachine

private def liftLoad (P : Nat → Nat → Prop) (q : Configuration) (k : Nat) :=
  P q.state (load q.counterZero q.counterOne k)

/-- One positive batch of a permitted branch. -/
def Advances (P : Nat → Nat → Prop) :=
  ∀ {s t i : Nat} {r : Task}, Order s r t → t ≤ 278 → 0 < i → r.accepts i →
    P s (r.quota * i) → P t (5 * (r.gain * i))

private theorem instruction {P : Nat → Nat → Prop} (step : Advances P)
    {q p : Configuration} (fire : u2Step q = some p) (k : Nat) :
    liftLoad P q k → liftLoad P p (k+1) := by
  have high := (u2Step_state_bounds fire).2
  obtain ⟨s,u,v⟩ := q
  unfold u2Step at fire
  cases op : u2At s with
  | none => simp [op] at fire
  | some i =>
    have result : execute i ⟨s,u,v⟩=some p := by simpa [op] using fire
    cases i with
    | halt => contradiction
    | inc side t =>
      cases side with
      | zero =>
        obtain rfl : p=⟨t,u+1,v⟩ := (Option.some.inj result).symm
        have path := step (Order.raiseTwo op) high (load_pos u v k) (.inl rfl)
        simpa [liftLoad,Task.quota,Task.gain,tick,load_left,← Nat.mul_assoc] using path
      | one =>
        obtain rfl : p=⟨t,u,v+1⟩ := (Option.some.inj result).symm
        have path := step (Order.raiseThree op) high (load_pos u v k) (.inl rfl)
        simpa [liftLoad,Task.quota,Task.gain,tick,load_right,← Nat.mul_assoc] using path
    | dec side t z =>
      cases side with
      | zero =>
        cases u with
        | zero =>
          obtain rfl : p=⟨z,0,v⟩ := (Option.some.inj result).symm
          have path := step (Order.testTwo op) high (load_pos 0 v k) (.inr (free_left v k))
          simpa [liftLoad,Task.quota,Task.gain,tick,← Nat.mul_assoc] using path
        | succ u =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj result).symm
          have path := step (Order.takeTwo op) high (load_pos u v k) (.inl rfl)
          simpa [liftLoad,Task.quota,Task.gain,tick,load_left,← Nat.mul_assoc] using path
      | one =>
        cases v with
        | zero =>
          obtain rfl : p=⟨z,u,0⟩ := (Option.some.inj result).symm
          have path := step (Order.testThree op) high (load_pos u 0 k) (.inr (free_right u k))
          simpa [liftLoad,Task.quota,Task.gain,tick,← Nat.mul_assoc] using path
        | succ v =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj result).symm
          have path := step (Order.takeThree op) high (load_pos u v k) (.inl rfl)
          simpa [liftLoad,Task.quota,Task.gain,tick,load_right,← Nat.mul_assoc] using path

/-- Every faithful implementation of a load transfer can follow a halting run. -/
theorem followLoad {n : Nat} (P : Nat → Nat → Prop) (init : P 1 (2^n))
    (step : Advances P) (halt : U2Halts n) :
    ∃ x > 0, P 278 x := by
  have path {q : Configuration} (run : Reaches u2Step (initialConfiguration n) q) :
      ∃ k, liftLoad P q k := by
    induction run with
    | refl =>
      refine ⟨0,?_⟩
      simp only [liftLoad,initialConfiguration,load,pow_zero,mul_one]
      exact init
    | tail _ h ih =>
      obtain ⟨k,walk⟩ := ih
      exact ⟨k+1,instruction step h k walk⟩
  obtain ⟨u,v,reach⟩ := halt
  obtain ⟨k,journey⟩ := path reach
  exact ⟨_,load_pos u v k,journey⟩

theorem encode {n : Nat} (halt : U2Halts n) :
    ∃ x>0, OneCounter.Reaches Edge (entry 1 (2^n)) (entry 278 x) :=
  followLoad (fun s x => OneCounter.Reaches Edge (entry 1 (2^n)) (entry s x))
    (.refl _) (fun order high pos ok path => path.trans (travel order high pos ok)) halt

end Planar.Shuttle
