import Planar.Quote

/-! Numerical operations possible after one synchronization. The four
commands all include the same three-digit guard and mask removal. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The candidate is checked by the table after the numerical operation. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | slide (e : Bool) {m : Nat} (pos : 0 < m) (eq : n=m+b.skip e) : Move b n m
  | grow : Move b n (n+b.rise)
  | contract (r : Ratio) {d m : Nat} (h : 7 ≤ d) (pos : 0 < m)
      (input : n=r.den*d) (output : m+b.fee r=r.num*d) : Move b n m

/-- The unary stream just after the mask has been removed. -/
def idle (n : Nat) := ray 1 (P^n) (1-P^n)

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0 < n) : 0 < m := by
  cases op with
  | slide _ pos _ | contract _ _ pos _ _ => exact pos
  | grow => omega

namespace Test
variable (t : Test) {n k : Nat}

/-- Continuation after an address-table exit. -/
def issue (c : Command) (n : Nat) := t.run ((Key.command t.board c).act (idle n))

theorem choose (hn : 0 < n) : t.issue .pick n ⤳ t.menu n := by
  have act := Pipe.port_act (c := 1) (s := 12*C) (q := Q) (h := -107)
    (by decide) (by decide) (P^n) (1-P^n)
  rw [show 1-P^n+ -107*P^n = 1-108*P^n by ring] at act
  exact (t.reader.same act).thenDo (t.firstGuess hn)

theorem slide (e : Bool) (n : Nat) : t.issue (.slide e) n ⤳ t.pay (t.board.skip e) n := by
  let tail := (Pipe.drain (t.board.skip e)).chain t.board.load
  have act := Pipe.port_act (c := 1) (s := 1) (q := 0) (h := 1)
    (by decide) (by decide) (P^n) (1-P^n)
  rw [show 1-P^n+1*P^n = 1 by ring] at act
  rw [issue, Key.command, Pipe.chain_act]
  exact (t.reader.same (tail.congruent act)).thenDo (t.charge _ n)

theorem grow (hn : 0 < n) : t.issue .rise n ⤳ t.pending (n+t.board.rise) := by
  let m := n+t.board.rise+t.board.fee .three
  have act := Pipe.port_act (c := 1) (s := -9*H) (q := 0)
    (h := 1-27*P^(t.board.rise+t.board.fee .three)) (by decide) (by decide) (P^n) (1-P^n)
  rw [show 1-P^n+(1-27*P^(t.board.rise+t.board.fee .three))*P^n = 1-27*P^m by
    unfold m; simp only [pow_add]; ring] at act
  have shift : wire 0 (-9*H) (P^n) (1-27*P^m) = ray H (-9*P^n) (1-27*P^m) := by
    unfold ray wire; congr 1; ring
  rw [shift] at act
  have step := (t.reader.same act).thenDo (t.tripleEnd hn (by unfold m; omega : 0 < m))
  have room : t.board.fee .three < m := by unfold m; omega
  rw [paid, pay, passed room, show m-t.board.fee .three=n+t.board.rise by unfold m; omega] at step
  exact step

/-- A synchronized command either fails or leaves a smaller word testing
the new exponent against the same periodic table. -/
theorem decode (hn : 0 < n) (op : Command) (hit : (t.issue op n).within k) :
    ∃ m, Move t.board n m ∧ (t.pending m).within k := by
  cases op with
  | slide e =>
    obtain ⟨lo,rest⟩ := (t.slide e n).1 k hit
    exact ⟨_, .slide e (by omega) (by omega),rest⟩
  | rise => exact ⟨_,.grow,(t.grow hn).1 k hit⟩
  | pick =>
    obtain ⟨r, d, pos, eq, enough, next⟩ := (t.choose hn).1 k hit
    exact ⟨_, .contract r pos (by omega) eq (by omega), next⟩

theorem encode {m : Nat} (hn : 0 < n) (step : Move t.board n m) (h : (t.pending m).succeeds) :
    ∃ op, (t.issue op n).succeeds := by
  cases step with
  | slide e pos eq =>
    refine ⟨.slide e,(t.slide e n).2 ⟨by omega, ?_⟩⟩
    rwa [show n-t.board.skip e=m by omega]
  | grow => exact ⟨.rise,(t.grow hn).2 h⟩
  | contract r pos target input output =>
    refine ⟨.pick,(t.choose hn).2 ⟨r, _, pos, input, by omega, ?_⟩⟩
    rwa [← output, Nat.add_sub_cancel]

end Test
end Planar.Sieve
