import Planar.Reader

/-!
# The first split and the translation

The choice command would produce +1 on Q at phase two, where
neither a port nor the payload admits it. The translation produces
+1 at the exit; passing it as ordinary bits would lead to −1 at R1.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

/-- At synchronization the table leaves a geometric series. -/
def idle (n : Nat) := ray 1 (Z^n) (1-Z^n)

/-- Begin either of the commands at length n. -/
def Test.issue (t : Test) (op : Command) (n : Nat) :=
  t.run [] ((Key.command t.board op).act (idle n))

private theorem launch (c : Chart) (n h : Nat) :
    SameLine (((Pipe.port 1 gain (1+Z^h) (by decide) (by decide)).chain
      (Pipe.offset c)).act (idle n)) (signal c (Z^n) (1+Z^(n+h))) := by
  have act := Pipe.port_act (c := 1) (s := gain)
    (h := 1+Z^h) (by decide) (by decide) (Z^n) (1-Z^n)
  rw [show 1-Z^n+(1+Z^h)*Z^n=1+Z^(n+h) by rw [pow_add]; ring] at act
  exact Pipe.follow act (offset_act _ _ _)

theorem pick_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .pick).act (idle n))
      (signal ⟨true,2⟩ (Z^n) (1+Z^(n+board.delay))) :=
  launch _ _ _

theorem rise_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .rise).act (idle n))
      (signal ⟨false,5⟩ (Z^n) (1+Z^(n+board.rise+board.fee))) := by
  rw [Nat.add_assoc]
  exact launch _ _ _

theorem steady_power {m : Nat} (big : 0<m) : Steady (1+Z^m) := by
  simpa using Tone.one.from_height 1 big

variable {t : Test} {n k m : Nat} {h : List Bool}

theorem chosen (pn : 0<n) (grid : 7 ∣ n) (hit : (t.issue .pick n).within k) :
    ∃ a b : Nat, n+t.board.delay=a+b ∧ a%7=5 ∧ b%7=3 ∧ 0<a ∧ 100<b ∧
      Entered t k ⟨false,0⟩ (Z^a) (1+Z^(a+b)+Z^a) := by
  have high := t.board.high
  have phase := t.board.phase
  have start := (show Hit t k [] _ from hit).transfer (pick_action t.board n)
  have base := steady_power (by omega : 0<n+t.board.delay)
  rw [← mul_one (Z^n)] at start
  rcases scan (Along.reset start) pn base.unit with ⟨h,last,live⟩|⟨a,lt,pos,slot,fire⟩
  · have loc : (mk true 2).advance (n-1)=mk true 1 := congrArg (mk true) (Fin.ext
      (by dsimp [advance]; omega))
    rw [loc] at last live
    have seen := crest_head (mk true 1) base.unit (Tone.one.relative base) (by decide)
    have read : Reading t k h _ _ .plain := live.reading last seen
    cases read with
    | bit _ eq go =>
      obtain ⟨⟨b,second⟩,_⟩ := second_bit base.unit (Tone.one.relative base) (by decide) last eq go
      cases b <;> contradiction
  · have idx := congrArg (fun c => c.i.val) slot
    dsimp [advance] at idx
    let b := n+t.board.delay-a
    have eq : n+t.board.delay=a+b := by unfold b; omega
    rw [eq,mul_one] at fire
    exact ⟨a,b,eq,by omega,by omega,pos,by omega,fire.transfer (split_action _ _ _)⟩

private theorem no_return (long : 0<m) (res : m%7=3)
    (run : Along t k ⟨false,5⟩ (-(Z^m)) (1+Z^m)) : False := by
  have base := steady_power long
  rw [← mul_neg_one] at run
  rcases scan run long base.unit with ⟨l,last,live⟩|⟨_,_,_,bad,_⟩
  · have loc : (mk false 5).advance (m-1)=mk false 0 := congrArg (mk false)
      (Fin.ext (by dsimp [advance]; omega))
    rw [loc] at last live
    have minus : Tone (-1) (-1) := by simp [Tone]
    have seen := crest_head (mk false 0) base.unit (minus.relative base) (by decide)
    have read : Reading t k l _ (-1) .plain := live.reading last seen
    cases read with
    | bit b eq _ => cases b <;> contradiction
  · exact (Bool.false_ne_true (congrArg Chart.q bad)).elim

theorem raised (pn : 0<n) (grid : 7 ∣ n) (hit : (t.issue .rise n).within k) :
    Paid t k (Z^(n+t.board.rise+t.board.fee)) 1 := by
  let m := n+t.board.rise+t.board.fee
  have long : 0<m := by unfold m; omega
  have res : m%7=3 := by
    have := t.board.whole
    have := t.board.shift
    unfold m; omega
  have base := steady_power long
  have start := (show Hit t k [] _ from hit).transfer (rise_action t.board n)
  rw [← mul_one (Z^n)] at start
  rcases scan (Along.reset start) pn base.unit with ⟨h,last,live⟩|⟨_,_,_,bad,_⟩
  · have loc : (mk false 5).advance (n-1)=mk false 4 := congrArg (mk false)
      (Fin.ext (by dsimp [advance]; omega))
    rw [loc] at last live
    have seen := crest_head (mk false 4) base.unit (Tone.one.relative base) (by decide)
    have read : Reading t k h _ _ .exit := live.reading last seen
    cases read with
    | bit _ eq go =>
      have miss := (second_bit base.unit (Tone.one.relative base) (by decide) last eq go).2
      rw [show 1-1*(1+Z^m)= -(Z^m) by ring] at miss
      exact (no_return long res miss).elim
    | exit _ fire =>
      have done := fire.transfer (exit_action _ _ _)
      rw [show -(1-(1+Z^m))=Z^m by ring] at done
      exact done
  · exact (Bool.false_ne_true (congrArg Chart.q bad)).elim

end Planar.Sieve
