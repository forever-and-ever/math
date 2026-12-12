import Planar.Synchronize

/-!
# Reading the divisibility table

The next pulse always lands n+1 blocks later. Every earlier delimiter
is ordinary. Either a blank rejects the stream or a common multiple
opens the gate. Checking all multiples suffices for the reverse direction.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape

variable (r : Ribbon) {t : Test} {i n k : Nat}

private theorem next_pulse (n : Nat) : (1:Int)=1*(1-Z^(n+1))+Z*Z^n := by
  rw [pow_succ']; ring

private theorem sound (pulse : r.Visiting t k (i+n) 1 (1-Z^(n+1))) (j : Nat)
    (last : r.size ∣ i+(n+1)*(j+1)) :
    r.cell (i+n)≠.blank ∧ r.Arrived t n k := by
  induction j using Nat.strong_induction_on generalizing i with
  | h j ih =>
    have live := (pulse.test (unit_period n) (next_pulse n) (by decide) (by decide)).2
    refine ⟨live,?_⟩
    by_cases edge : r.cell (i+n)=.endMark
    · obtain ⟨b,h,ok,hist,hit⟩ := pulse
      rw [r.gateStep n ok edge] at hit
      exact ⟨h,hist,hit⟩
    cases j with
    | zero => exact (edge ((r.delimiter _).mpr (by simpa [Nat.add_assoc] using last))).elim
    | succ j =>
      have free : r.cell (i+n)=.free := by cases h : r.cell (i+n) <;> first | rfl | contradiction
      have next := pulse.advance (unit_period n) (next_pulse n) (.inr ⟨rfl,free⟩)
      have later : r.Visiting t k (i+n+1+n) 1 (1-Z^(n+1)) :=
        Visiting.skip (unit_period n) (by rwa [mul_one])
      exact (ih j (by omega) later (by rw [Nat.mul_succ] at last; convert last using 1; ring)).2

private theorem gaps {y : Int} {b : Bool} (ok : b → 8 ∣ i)
    (win : ∀ c, (c=true → 8 ∣ i+n) → Replays t (r.frame (i+n) c 1 y)) :
    Replays t (r.frame i b (Z^n) y) := by
  induction n generalizing i b with
  | zero => simpa using win b ok
  | succ n ih =>
    refine restore (d := 0) (u := Z^n) (by rw [pow_succ']; ring) (.inl rfl) ok (ih (by simp) ?_)
    rwa [show i+1+n=i+n.succ by omega]

private theorem turns (safe : ∀ z, n+1 ∣ z+1 → r.cell z≠.blank)
    (win : Replays t (r.gate n)) (j : Nat)
    (start : n+1 ∣ i) (last : r.size ∣ i+(n+1)*(j+1)) {b : Bool} (ok : b → 8 ∣ i+n) :
    Replays t (r.frame (i+n) b 1 (1-Z^(n+1))) := by
  induction j using Nat.strong_induction_on generalizing i b with
  | h j ih =>
    by_cases edge : r.cell (i+n)=.endMark
    · rwa [r.gateStep n ok edge]
    cases j with
    | zero => exact (edge ((r.delimiter _).mpr (by simpa [Nat.add_assoc] using last))).elim
    | succ j =>
      have mark : n+1 ∣ i+n+1 := by rw [Nat.add_assoc]; exact dvd_add start (dvd_refl _)
      have live := safe _ mark
      have free : r.cell (i+n)=.free := by cases h : r.cell (i+n) <;> first | rfl | contradiction
      refine restore (next_pulse n) (.inr ⟨rfl,free⟩) ok
        (r.gaps (fun _ => r.spaced _ live) (fun _ prior => ih j (by omega) mark ?_ prior))
      rw [Nat.mul_succ] at last; convert last using 1; ring

theorem lookup (load : t.board.load=r.load) (early : i<n+1) :
    (∀ k, (t.pending (n+1) i).within k → r.cell n≠.blank ∧ r.Arrived t n k) ∧
    ((∀ z, n+1 ∣ z+1 → r.cell z≠.blank) → Replays t (r.gate n) →
      (t.pending (n+1) i).succeeds) := by
  have last : r.size ∣ 0+(n+1)*(r.size-1+1) := by
    rw [zero_add,Nat.sub_add_cancel r.positive]; exact dvd_mul_left _ _
  have start := t.same [] (r.load_act i (Z^(n-i)) 1)
  rw [← pow_succ',← pow_add,show i+(n-i+1)=n+1 by omega,
    show n-i+1=n+1-i by omega,← load] at start
  constructor
  · intro k hit
    have run : r.Visiting t k i (Z^(n-i)) (1-Z^(n+1)) :=
      ⟨false,[],by simp,.inl rfl,start.1 k hit⟩
    have pulse : r.Visiting t k (i+(n-i)) 1 (1-Z^(n+1)) :=
      Visiting.skip (unit_period n) (by rwa [mul_one])
    rw [show i+(n-i)=0+n by omega] at pulse
    simpa using r.sound pulse (r.size-1) last
  · intro safe win
    refine start.2 (r.gaps (by simp) ?_)
    rw [show i+(n-i)=0+n by omega]
    exact fun _ prior => r.turns safe win _ (dvd_zero _) last prior

end Planar.Sieve.Ribbon
