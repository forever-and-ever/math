import Planar.Charge

/-! # One translation and two contractions -/

namespace Planar.Sieve
open Mortality Compiler Tape
open Planar.Shuttle (Ratio)

/-- The clearance equation for a contraction. -/
def Board.bill (b : Board) (n m : Nat) (r : Ratio) :=
  r.den*(m+b.fee)=r.num*(n+b.delay)

/-- Numerical transitions before checking the destination against the table. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | grow : Move b n (n+b.rise)
  | contract (r : Ratio) {m : Nat} (pos : 0<m) (eq : b.bill n m r) : Move b n m

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0<n) : 0<m := by
  cases op with
  | contract _ pos _ => exact pos
  | grow => omega

namespace Test
variable (t : Test) {n k m : Nat} {r : Ribbon}

theorem decode (load : t.board.load=r.load) (pn : 0<n) (grid : 7 ∣ n)
    (op : Command) (hit : (t.issue op n).within k) :
    ∃ m, Move t.board n m ∧ (t.pending m).within k := by
  cases op with
  | rise =>
    obtain ⟨m,_,eq,live⟩ := (raised pn grid hit).power
    obtain rfl : m=n+t.board.rise := by omega
    exact ⟨_,.grow,live⟩
  | pick =>
    obtain ⟨a,b,shape,ra,rb,pa,pb,start⟩ := chosen pn grid hit
    obtain ⟨law,h⟩ := outcomes (r.strict load) pa ra rb pb start
    obtain ⟨m,p,raw,live⟩ := h.power
    rcases law with two|three
    · exact ⟨m,.contract .two p (by change 3*_=2*_; omega),live⟩
    · exact ⟨m,.contract .three p (by change 8*_=3*_; omega),live⟩

theorem encode (pn : 0<n) (grid : 7 ∣ n) (endAt : 7 ∣ m) (move : Move t.board n m)
    (win : (t.pending m).succeeds) : ∃ op, (t.issue op n).succeeds := by
  have high := t.board.high
  have fee := t.board.large
  have phase := t.board.shift
  cases move with
  | grow => exact ⟨.rise,buy_rise pn grid (purchase rfl win)⟩
  | contract r pos bill =>
    refine ⟨.pick,?_⟩
    cases r <;> simp only [Board.bill,Ratio.den,Ratio.num] at bill
    · exact buy_two (k := (m+t.board.fee)/2) (by omega) (by omega)
        (by omega) grid (by omega) (purchase (by omega) win)
    · exact buy_three (k := (m+t.board.fee)/3) (by omega) (by omega)
        (by omega) grid (by omega) (purchase (by omega) win)

end Test
end Planar.Sieve
