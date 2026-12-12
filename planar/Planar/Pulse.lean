import Planar.Circuit

/-! Read a leading monomial. All intervening zero deletions use one letter. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The complete list of generators enabled at a nonterminal digit. -/
abbrev Only (g : Int) (ks : List Key) : Prop :=
  (¬ P ∣ g-ready) ∧ (Key.all.filter fun a => decide (P ∣ g-a.guard)) = ks ∧
    ks.all (fun a => a.guard == g) = true

namespace Test
variable (t : Test)

theorem scan {B : Int} (unit : ¬P ∣ B) (s D : Int) (n : Nat) (pos : 0 < n) :
    t.run (ray s (P^n*D) B) ⤳ t.run (ray s (P*D) B) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rw [pow_one]; exact Flow.refl _
    | succ n =>
      rw [pow_succ', mul_assoc]
      have read := wire_zero 0 s unit (dvd_mul_of_dvd_left (power_hit (Nat.succ_pos n)) D)
      refine Routes.thenDo (b := t.run (ray s (P^(n+1)*D) B)) ?_ (ih (Nat.succ_pos n))
      refine Reader.single (a := .pulse) read (by change ¬P ∣ 0-ready; decide) ?_ ?_
      · change (Key.all.filter fun a => decide (P ∣ 0-a.guard)) = [.pulse]
        decide
      · change SameLine (((Pipe.cut 0).chain (Pipe.drain 0)).act _) _
        rw [Pipe.chain_act, Pipe.drain_zero]
        exact cut_zero 0 s _ _

variable {A B s d : Int} {n : Nat}

theorem leading (pos : 0 < n) (unit : ¬ P ∣ B) (D : Int) (eq : A = P^n*D) :
    t.run (ray s A B) ⤳ t.run (ray s (P*D) B) := eq ▸ t.scan unit s D n pos

theorem miss (pos : 0 < n) (unit : ¬ P ∣ B) (d : Int)
    (off : Only (s*d) []) {D : Int} (eq : A = P^n*D) (digit : P ∣ D-d*B) :
    t.run (ray s A B) ⤳ dead := by
  refine (t.leading pos unit D eq).thenDo ?_
  have see : Sees (ray s (P*D) B) (s*d) := by
    simpa only [zero_add] using wire_sees 0 s unit (A := P*D) rfl digit
  exact Reader.wrong see off.1 off.2.1

private theorem stop_at {U : Int} (s d : Int) (unit : ¬P ∣ B) (low : P ∣ U) :
    Sees (ray s (P*(d*B+U)) B) (s*d) := by
  simpa only [zero_add] using wire_sees (d := d) 0 s unit
    (A := P*(d*B+U)) rfl (by simpa using low)

private theorem emit_at {U : Int} (s d : Int) {a : Key} (mark : a.guard = s*d) :
    SameLine ((t.reader.deck.tile a).act (ray s (P*(d*B+U)) B))
      ((a.rest t.board).act (ray s U B)) := by
  change SameLine (((Pipe.cut a.guard).chain (a.rest t.board)).act _) _
  rw [Pipe.chain_act, mark]
  refine Pipe.congruent _ ?_
  simpa only [zero_add] using
    cut_wire (s := s) (q := 0) (d := d) (B := B) (U := U) (A := P*(d*B+U)) rfl

/-- A forced scan emits the prescribed residual. -/
theorem one (pos : 0 < n) (unit : ¬P ∣ B) (d : Int) (a : Key)
    (pin : Only (s*d) [a]) {U : Int} (low : P ∣ U) (eq : A = P^n*(d*B+U)) :
    t.run (ray s A B) ⤳ t.run ((a.rest t.board).act (ray s U B)) := by
  have mark : a.guard = s*d := by simpa using pin.2.2
  exact (t.leading pos unit _ eq).thenDo
    (Reader.single (a := a) (stop_at s d unit low) pin.1 pin.2.1 (t.emit_at s d mark))

/-- Both letters at a genuine fork consume the same marker. -/
theorem choice (pos : 0 < n) (unit : ¬P ∣ B) (d : Int) (a b : Key)
    (pin : Only (s*d) [a,b]) {U : Int} (low : P ∣ U) (eq : A = P^n*(d*B+U)) :
    t.run (ray s A B) ⤳ fork (t.run ((a.rest t.board).act (ray s U B)))
      (t.run ((b.rest t.board).act (ray s U B))) := by
  have mark : a.guard = s*d ∧ b.guard = s*d := by simpa using pin.2.2
  exact (t.leading pos unit _ eq).thenDo
    (Reader.double (a := a) (b := b) (stop_at s d unit low) pin.1 pin.2.1
      (t.emit_at s d mark.1) (t.emit_at s d mark.2))

theorem port (s k q c h : Int) (ok : ¬P ∣ s*k) (oc : ¬P ∣ c) {f : Pipe}
    (code : f = Pipe.port (s*k) q c h ok oc)
    {U V : Int} (eq : B+h*U = V) :
    t.run (f.act (ray s (k*U) B)) ⤳ t.run (wire q c U V) := by
  rw [code, ← eq, show ray s (k*U) B = ray (s*k) U B by simp only [ray, wire, mul_assoc]]
  exact t.reader.same (Pipe.port_act ok oc U B)

theorem charge (k n : Nat) :
    t.run (((Pipe.drain k).chain t.board.load).act (ray 1 (P^n) 1)) ⤳ t.pay k n := by
  rw [Pipe.chain_act]
  by_cases enough : k < n
  · rw [pay, passed enough]
    have eq : SameLine ((Pipe.drain k).act (ray 1 (P^n) 1)) (ray 1 (P^(n-k)) 1) := by
      have drain := Pipe.drain_act k (P^(n-k)) 1
      rw [← pow_add, Nat.add_sub_of_le enough.le] at drain
      exact drain
    exact t.reader.same (t.board.load.congruent eq)
  · rw [pay, failed enough]
    refine ⟨fun _ h => ?_, False.elim⟩
    have nz := (Pipe.drain k).nz (wire_nonzero 0 1 (P^n) (B := 1) (by decide))
    exact enough (Pipe.drain_bound (t.board.load.back nz
      (Reader.Hit.live h (t.board.load.nz nz))))

theorem finish (s k h : Int) (ok : ¬P ∣ s*k) (r : Ratio) {f : Pipe}
    (code : f = (Pipe.port (s*k) 0 1 h ok (by decide)).chain
      ((Pipe.drain (t.board.fee r)).chain t.board.load))
    (eq : B+h*P^n = 1) :
    t.run (f.act (ray s (k*P^n) B)) ⤳ t.paid r n := by
  rw [code, Pipe.chain_act, show ray s (k*P^n) B = ray (s*k) (P^n) B by
    simp only [ray, wire, mul_assoc]]
  have endAt := Pipe.port_act (s := 1) (q := 0) (h := h) ok (by decide) (P^n) B
  rw [eq] at endAt
  exact (t.reader.same (Pipe.congruent _ endAt)).thenDo (t.charge _ _)

end Test
end Planar.Sieve
