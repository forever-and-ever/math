import Planar.Quote

/-! Numerical operations possible after one synchronization. Both
commands include the same seven-digit guard and mask removal. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The candidate is checked by the table after the numerical operation. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | grow : Move b n (n+b.rise)
  | contract (r : Ratio) {d m : Nat} (pos : 0 < m)
      (input : n+5=r.den*d) (output : m+b.fee r=r.num*d) : Move b n m

/-- The unary stream just after the mask has been removed. -/
def idle (n : Nat) := ray 1 (P^n) (1-P^n)

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0 < n) : 0 < m := by
  cases op with
  | contract _ pos _ _ => exact pos
  | grow => omega

namespace Test
variable (t : Test) {n k : Nat}

/-- Continuation after an address-table exit. -/
def issue (c : Command) (n : Nat) := t.run [] ((Key.command t.board c).act (idle n))

theorem choose (hn : 0<n) (grid : 13 ∣ n) : t.issue .pick n ⤳ t.menu n := by
  have act : SameLine ((Key.command t.board .pick).act (idle n))
      (wire (Chart.guess.atBit 3) kick (P^n*T) (T+L*P^(n+5))) := by
    rw [Key.command,Pipe.port,idle,ray,wire,Pipe.change_act,wire,pow_add]
    exact scaled (s := 1) (by decide) (by ring) (by ring)
  exact (t.same [] act).thenDo ((t.start_here _ _ _ _ _).thenDo (t.firstGuess hn grid))

theorem grow (hn : 0<n) (grid : 13 ∣ n) : t.issue .rise n ⤳ t.pending (n+t.board.rise) := by
  let m := n+t.board.rise+t.board.fee .three
  have act := Pipe.port_act (c := 1) (s := H) (q := Chart.fork.atBit 3)
    (h := 1+P^(t.board.rise+t.board.fee .three)) (by decide) (by decide) (P^n) (1-P^n)
  rw [show 1-P^n+(1+P^(t.board.rise+t.board.fee .three))*P^n = 1+P^m by
    unfold m; simp only [pow_add]; ring] at act
  have path := t.triple hn (by unfold m; omega : 0<m) (fun _ => by omega)
    (i := 3) (advance_phase (by change (3+_)%13=2; omega))
  have room : t.board.fee .three < m := by unfold m; omega
  rw [paid,pay,passed room,show m-t.board.fee .three=n+t.board.rise by unfold m; omega] at path
  exact (t.same [] act).thenDo ((t.start_here _ _ _ _ _).thenDo path)

theorem decode (hn : 0<n) (grid : 13 ∣ n) (op : Command) (hit : (t.issue op n).within k) :
    ∃ m, Move t.board n m ∧ (t.pending m).within k := by
  cases op with
  | rise => exact ⟨_,.grow,(t.grow hn grid).1 k hit⟩
  | pick =>
    obtain ⟨r,d,eq,enough,next⟩ := (t.choose hn grid).1 k hit
    exact ⟨_,.contract r (by omega) eq (by omega),next⟩

theorem encode {m : Nat} (hn : 0<n) (grid : 13 ∣ n) (step : Move t.board n m)
    (h : (t.pending m).succeeds) : ∃ op, (t.issue op n).succeeds := by
  cases step with
  | grow => exact ⟨.rise,(t.grow hn grid).2 h⟩
  | contract r target input output =>
    refine ⟨.pick,(t.choose hn grid).2 ⟨r,_,input,by omega,?_⟩⟩
    rwa [← output,Nat.add_sub_cancel]

end Test
end Planar.Sieve
