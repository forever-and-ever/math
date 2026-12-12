import Planar.Echo
import Planar.Fifths
import Planar.Sixth

/-!
# The exact arithmetic menu

The two-fifths exit and the sixth pay the same charge. The extra
two-term exit is excluded by separation, not by the pulse reader.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- The clearance equation at a contraction. -/
def Board.bill (b : Board) (n m : Nat) : Ratio → Prop
  | .six => 6*(m+b.fee false+1)=n+b.delay
  | .two => 5*(m+b.fee false)+1=2*(n+b.delay)
  | .three => 5*(m+b.fee true)+4=3*(n+b.delay)

/-- Numerical transitions before checking the destination against the table. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | grow : Move b n (n+b.rise)
  | contract (r : Ratio) {m : Nat} (pos : 0<m) (eq : b.bill n m r) : Move b n m

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0<n) : 0<m := by
  cases op with
  | contract _ pos _ => exact pos
  | grow => omega

/-- The legal input rules out a common delimiter before the bad pulse. -/
def Ribbon.Shield (r : Ribbon) (board : Board) (n : Nat) :=
  ∀ a b, n+board.delay=a+b → 2*b=3*a+1 → board.fee true<a →
    r.Separated (a-board.fee true) (b-board.fee true)

namespace Test
variable (t : Test) {n k m : Nat} {r : Ribbon}

private theorem decoy {a b : Nat} (load : t.board.load=r.load) (safe : r.Shield t.board n)
    (shape : n+t.board.delay=a+b) (ra : a%9=1) (rb : b%9=2) (link : 2*b=3*a+1)
    (run : Paid t k true (Z^a-Z^b) 1) : False := by
  have cost := t.board.shift true
  let p := t.board.fee true
  have unit : ¬P ∣ 1-Z^(b-a) := by rw [Z_delay]; exact power_unit _ (by omega)
  have eq : Z^a-Z^b=Z^a*(1-Z^(b-a)) := by rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (by omega)]
  have low : p<a := Paid.room (third := true) (t := t) (n := k) (k := a) (v := 1-Z^(b-a))
    (y := 1) (by rwa [← eq]) (by decide) unit
  obtain ⟨x,ex⟩ : ∃ x, a=p+(x+1) := ⟨a-p-1,by omega⟩
  obtain ⟨y,ey⟩ : ∃ y, b=p+(y+1) := ⟨b-p-1,by omega⟩
  have apart := safe a b shape link low
  change r.Separated (a-p) (b-p) at apart
  rw [ex,ey,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at apart
  rw [ex,ey,pow_add,pow_add Z p,← mul_sub] at run
  exact Ribbon.echo load (by omega) (by omega) apart (run.transfer (pay_action _ _ _ _))

theorem decode (load : t.board.load=r.load) (safe : r.Shield t.board n)
    (pn : 0<n) (grid : 9 ∣ n) (op : Command) (hit : (t.issue op n).within k) :
    ∃ m, Move t.board n m ∧ (t.pending m).within k := by
  cases op with
  | rise =>
    obtain ⟨m,_,eq,live⟩ := (raised pn hit).power
    obtain rfl : m=n+t.board.rise := by omega
    exact ⟨_,.grow,live⟩
  | pick =>
    obtain ⟨a,b,shape,ra,rb,pa,pb,start⟩ := chosen pn grid hit
    rcases outcomes (r.strict load) pa ra rb pb start with
      ⟨eq,h⟩|⟨eq,h|h|h⟩
    · obtain ⟨m,p,raw,live⟩ := h.power
      exact ⟨m,.contract .six p (by rw [Board.bill]; omega),live⟩
    · obtain ⟨m,p,raw,live⟩ := h.power
      exact ⟨m,.contract .two p (by rw [Board.bill]; omega),live⟩
    · obtain ⟨m,p,raw,live⟩ := h.power
      exact ⟨m,.contract .three p (by rw [Board.bill]; omega),live⟩
    · exact (t.decoy load safe shape ra rb eq h).elim

theorem encode (large : ∀ b, t.board.delay≤t.board.fee b)
    (pn : 0<n) (grid : 9 ∣ n) (endAt : 9 ∣ m) (move : Move t.board n m)
    (win : (t.pending m).succeeds) : ∃ op, (t.issue op n).succeeds := by
  have high := t.board.high
  have fee := large false
  have third := large true
  have phase := t.board.shift false
  have turn := t.board.shift true
  have shift := t.board.phase
  cases move with
  | grow => exact ⟨.rise,buy_rise pn (purchase rfl win)⟩
  | contract r pos bill =>
    refine ⟨.pick,?_⟩
    cases r <;> rw [Board.bill] at bill
    · exact buy_six (b := m+t.board.fee false+1) (by omega) (by omega)
        (by omega) grid (by omega) (purchase (by omega) win)
    · exact buy_two (f := (m+t.board.fee false+1)/2) (by omega) (by omega)
        (by omega) grid (by omega) (purchase (by omega) win)
    · exact buy_three (f := (m+t.board.fee true+2)/3) (by omega) (by omega)
        (by omega) grid (by omega) (purchase (by omega) win)

end Test
end Planar.Sieve
