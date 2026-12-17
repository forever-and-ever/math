import Planar.RelayRow

/-!
# Every successful control prefix extends

The local equations use only the proposed settings of the switches
and settings already made. At the initial frame a change of plan is
unconstrained. Thereafter a change preserves the lookahead and the
past. In the silent suffix the original plan suffices.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section

variable {g : Scale} {target i n : ℕ} {p q : Plan g target} {x : Grid g target}

namespace Grid

theorem Follows.more (prior : x.Follows p n) (next : ∀ s i, x s i n = p.grid s i n) :
    x.Follows p ((n:ℤ)+1) := by
  intro s j u lt
  rcases lt_or_eq_of_le (show u ≤ (n:ℤ) by omega) with prev|now
  · exact prior s j u prev
  · rw [now,next]

theorem Follows.empty (prior : x.Follows p 0) (high : 180*beat ≤ target) (q : Plan g target) :
    x.Follows q 0 := by
  intro s j u lt
  rw [prior s j u lt,p.dark high s j u lt,q.dark high s j u lt]

theorem Follows.copy (prior : x.Follows p n) (high : 180*beat ≤ target)
    (old : ∀ k < n, p.fires k = q.fires k) : x.Follows q n := by
  have changePlan : p.grid.Follows q n := by
    clear prior
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact Follows.empty (p := p) (fun _ _ _ _ => rfl) high q
    | succ n ih =>
      have past := ih (fun k lt => old k (Nat.lt_succ_of_lt lt))
      rw [Nat.cast_succ]
      exact past.more ((p.checked high n).force high past
        (by rw [p.ballot,p.bank_nat,old n (Nat.lt_succ_self _)]))
  exact fun s j u lt => (prior s j u lt).trans (changePlan s j u lt)

/-- What can be retained of a reference plan when one more
frame is checked. -/
structure Retains (p q : Plan g target) (i : ℕ) : Prop where
  past : ∀ k < i, q.fires k = p.fires k
  look : i ≠ 0 → q.card i = p.card i
  suffix : i ≠ 0 → q = p ∨ q.LiveAt i ∧ p.LiveAt i

theorem Checked.extend (ok : x.Checked n) (prior : x.Follows p n)
    (high : 180*beat ≤ target) :
    ∃ q : Plan g target, Retains p q n ∧ x.Follows q ((n:ℤ)+1) := by
  have flow := obey ok.tied.safe prior ok.tied.one ok.balance
  have assign : ∃ q : Plan g target, Retains p q n ∧ x.ballot n = q.fires n := by
    by_cases atZero : n = 0
    · subst n
      obtain ⟨q,agree⟩ := flow.first
      exact ⟨q,⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun ne => (ne rfl).elim,
        fun ne => (ne rfl).elim⟩,agree⟩
    · obtain ⟨q,look,earlier,hit,endAt⟩ := flow.advance atZero (ok.cold high prior atZero)
      exact ⟨q,⟨earlier,fun _ => look,fun _ => endAt⟩,hit.symm⟩
  obtain ⟨q,kept,live⟩ := assign
  have back := prior.copy high (fun k lt => (kept.past k lt).symm)
  exact ⟨q,kept,back.more (ok.force high back live)⟩

/-- Every certified finite prefix comes from a complete plan. -/
theorem certified (high : 180*beat ≤ target) (n : ℕ) :
    ((∀ s i t, t < 0 → x s i t = 0) ∧ ∀ k : ℕ, k < n → x.Checked k) →
    ∃ p : Plan g target, x.Follows p n := by
  rintro ⟨dark,clear⟩
  induction n with
  | zero =>
    refine ⟨Plan.short g target,?_⟩
    rw [Nat.cast_zero]
    exact fun s i t lt => (dark s i t lt).trans ((Plan.short g target).dark high s i t lt).symm
  | succ n ih =>
    obtain ⟨q,prior⟩ := ih fun k lt => clear k (Nat.lt_succ_of_lt lt)
    obtain ⟨a,_,now⟩ := (clear n (Nat.lt_succ_self _)).extend prior high
    exact ⟨a,by rw [Nat.cast_succ]; exact now⟩

end Grid
end

end Planar.Relay
