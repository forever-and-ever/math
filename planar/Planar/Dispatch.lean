import Planar.Quote

/-! Parse an arbitrary product from the command port. One operation consumes
at least its first letter, and returns to the common address test. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Permitted numerical operations before the table checks their outputs. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | slide (e : Edit) {m : Nat} (pos : 0 < m) (eq : n=m+b.skip e+1) : Move b n m
  | grow (k : Bool) : Move b n (n+b.rise k)
  | contract (r : Ratio) {d m : Nat} (h : 0 < d) (long : 1 < r.wait*d) (pos : 0 < m)
      (input : n=r.den*d) (output : m+b.fee r=r.num*d) : Move b n m

/-- Boundary line representing the positive exponent n. -/
def idle (n : Nat) := wire ready 1 (P^n) (1-P^n)

theorem idle_sees {n : Nat} (hn : 2 ≤ n) : Sees (idle n) ready := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [idle, pow_succ']
  have safe := power_unit (m+1) (by omega)
  rw [pow_succ'] at safe
  exact wire_zero _ _ safe (power_hit (by omega))

theorem idle_point (n : Nat) : SameLine (idle (n+1)) (point 1000 n n) := by
  rw [idle, wire, point, phasePoint_eq_integerVector]
  change SameLine _ (integerVector (P^n+ready*(1-P^(n+1))) _)
  exact scaled (s := P) (by decide) (by rw [pow_succ']; ring) rfl

namespace Test
variable (t : Test)

/-- Continuation after the command letter. -/
def issue (k : Key) (n : Nat) := t.run ((t.board.deck.tile k).act (idle n))

private theorem startPulse (m : Nat) (q s h : Int) (hs : ¬P ∣ s) (B : Int)
    (eq : 1-P^(m+1)+h*P^m=B) :
    SameLine (((Pipe.cut ready).chain (Pipe.port 1 q s h (by decide) hs)).act (idle (m+1)))
      (wire q s (P^m) B) := by
  have act := Pipe.zero (src := ready) (s := 1) (dst := q) (t := s) (h := h)
    (A := P^m) (B := 1-P^(m+1)) (by decide) hs
  rw [eq, ← pow_succ'] at act
  exact act

theorem pick {n : Nat} (hn : 2 ≤ n) : t.issue .pick n ⤳ t.menu n 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have act := startPulse m 7000 1 (-31*P) (by decide) (1-32*P^(m+1)) (by rw [pow_succ']; ring)
  exact (t.reader.same act).thenDo (t.firstGuess (by omega : 0 < m) (by decide : 0 < 1))

theorem slide (e : Edit) {n : Nat} (hn : 2 ≤ n) :
    t.issue (.slide e) n ⤳ t.pay (t.board.skip e) (n-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have act := startPulse m 0 1 P (by decide) 1 (by rw [pow_succ']; ring)
  let tail := (Pipe.drain (t.board.skip e)).chain t.board.load
  have same : SameLine ((t.board.deck.tile (.slide e)).act (idle (m+1))) (tail.act (ray 1 (P^m) 1)) := by
    have next := tail.congruent act
    simp only [tail, Pipe.chain_act] at next
    simp only [Board.deck, Deck.tile, Key.guard, Key.rest, tail, Pipe.chain_act]
    exact next
  exact (t.reader.same same).thenDo (t.charge _ m)

theorem grow (k : Bool) {n : Nat} (hn : 2 ≤ n) :
    t.issue (.grow k) n ⤳ t.pending (n+t.board.rise k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let y := m+1+t.board.rise k
  have pos : 0 < y := by unfold y; omega
  have act := startPulse m 0 157 (P*(1-P^t.board.rise k)) (by decide) (1-P^y)
    (by unfold y; rw [pow_add, pow_succ']; ring)
  have endAt := t.one (s := 157) (A := P^m) (by omega : 0 < m)
    (power_unit y pos) 1 .sum (by decide) (power_hit pos) (by ring)
  refine ((t.reader.same act).thenDo endAt).thenDo ?_
  have clean := Pipe.port_act (c := 157) (s := 1) (q := 0) (h := 1)
    (by decide) (by decide) (P^y) (1-P^y)
  rw [show 1-P^y+1*P^y=1 by ring] at clean
  change t.run (((Pipe.port 157 0 1 1 (by decide) (by decide)).chain t.board.load).act _) ⤳ _
  rw [Pipe.chain_act]
  exact t.reader.same (t.board.load.congruent clean)

private theorem commandChoices :
    t.reader.deck.choices ready =
      [.slide .row, .slide .lane, .slide .column, .grow false, .grow true, .pick] := by
  change (Key.all.filter fun a => decide (P ∣ ready-a.guard)) = _
  decide

theorem inspect {n k : Nat} (hn : 2 ≤ n) (h : t.reader.Hit k (idle n)) :
    SameLine (idle n) t.target ∨
      ∃ y m, Move t.board n y ∧ m<k ∧ (t.pending y).within m := by
  rcases h.peel (idle_sees hn) with done | ⟨a, ha, m, lt, tail⟩
  · exact .inl done
  right
  have subtract (e : Edit) (w : (t.issue (.slide e) n).within m) :
      ∃ y j, Move t.board n y ∧ j<k ∧ (t.pending y).within j := by
    obtain ⟨enough, next⟩ := (t.slide e hn).1 m w
    exact ⟨_, m, .slide e (by omega) (by omega), lt, next⟩
  have add (b : Bool) (w : (t.issue (.grow b) n).within m) :
      ∃ y j, Move t.board n y ∧ j<k ∧ (t.pending y).within j :=
    ⟨_, m, .grow b, lt, (t.grow b hn).1 m w⟩
  rw [t.commandChoices] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact subtract .row tail
  · exact subtract .lane tail
  · exact subtract .column tail
  · exact add false tail
  · exact add true tail
  · obtain ⟨r, d, pos, eq, long, enough, next⟩ := (t.pick hn).1 m tail
    exact ⟨_, m, .contract r pos long (by omega) eq (by omega), lt, next⟩

theorem send {n y : Nat} (hn : 2 ≤ n) (step : Move t.board n y) (h : (t.pending y).succeeds) :
    (t.run (idle n)).succeeds := by
  have emit (a : Key) (ha : a ∈ Key.all) (win : (t.issue a n).succeeds) :
      (t.run (idle n)).succeeds :=
    Reader.prepend (r := t.reader) (a := a) ha (.refl _) win
  cases step with
  | slide e pos eq =>
    refine emit (.slide e) (by cases e <;> decide) ((t.slide e hn).2 ⟨by omega, ?_⟩)
    rwa [show n-1-t.board.skip e=y by omega]
  | grow b => exact emit (.grow b) (by cases b <;> decide) ((t.grow b hn).2 h)
  | contract r pos long target input output =>
    refine emit .pick (by decide) ((t.pick hn).2 ⟨r, _, pos, input, long, by omega, ?_⟩)
    rwa [← output, Nat.add_sub_cancel]

end Test
end Planar.Sieve
