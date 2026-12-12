import Planar.Transfer

/-! # Constructing words in the eight-letter alphabet

The converse constructions need no residue hypotheses. A successful suffix
already forces integrality at each earlier point of the prescribed word.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

/-- At synchronization the table leaves a geometric series. -/
def idle (n : Nat) := ray 1 (Z^n) (1-Z^n)

/-- Begin either of the commands at length n. -/
def Test.issue (t : Test) (op : Command) (n : Nat) :=
  t.run [] ((Key.command t.board op).act (idle n))

/-- Some word succeeds from the given line with empty history. -/
abbrev Replays (t : Test) (v : Vec2) := (t.run [] v).succeeds

theorem prefix_line (l : List Bool) (x y : Int) :
    SameLine (readBits l (wrap (l.map dye) x y)) (integerVector x y) := by
  induction l with
  | nil => simp [readBits,wrap,digits]; exact .refl _
  | cons a l ih =>
    refine (read_same l (v := (Pipe.cut _).act _) ?_).trans ih
    rw [List.map_cons,wrap,Pipe.cut_act,digits,List.length_cons,pow_succ',wrap]
    exact scaled (s := P) (by decide) (by ring) (by ring)

theorem read_header (q : Chart) (v b : Int) :
    SameLine (readBits q.flag.bits (signal q (Z*v) b)) (crest q v b) :=
  (read_same _ (header_line q v b)).trans (prefix_line _ _ _)

variable {t : Test} {q l : Chart} {a b v u : Int} {k : Nat} {w : Vec2}

theorem Replays.prior {v : Vec2} (win : Replays t v) (h : List Bool) :
    (t.run h v).succeeds := by
  obtain ⟨n,hit⟩ := win
  exact ⟨n,by simpa only [Test.run,List.append_nil] using Test.extend hit h⟩

/-- Supply the header, but keep its bits available as a guard. -/
def Primed (t : Test) (q : Chart) (v b : Int) :=
  (t.run q.flag.bits (crest q v b)).succeeds

theorem Primed.fire (key : Key) (guard : key.pre=q.flag.bits)
    (line : SameLine ((key.fire t.board).act (crest q v b)) w)
    (win : Replays t w) : Primed t q v b :=
  Test.prepend (a := key) (by rw [guard]) ((t.same _ line).2 (win.prior _))

theorem Primed.pass (d : Int) (x : Bool) (one : mark q.bit+d=mark x)
    (two : mark q.tail+d=mark x) (eq : u=v-d*b)
    (win : Replays t (signal (q.advance 1) u b)) : Primed t q v b :=
  Test.write x (Test.write x ((t.same _ (crest_pass one two eq)).2 (win.prior _)))

theorem Replays.atBlock (high : 0<k) (slot : q.advance (k-1)=l)
    (win : Primed t l v b) : Replays t (signal q (Z^k*v) b) := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    refine Test.prefix_bits q.flag.bits _ ((t.same _ (read_header q _ _)).2 ?_)
    cases k with
    | zero =>
      rw [Nat.sub_self,Chart.begin] at slot
      rw [List.nil_append,pow_zero,one_mul,slot]
      exact win
    | succ k =>
      have first : mark q.bit+0=mark q.bit := by ring
      have last : mark q.tail+0=mark q.tail := by ring
      refine Test.write q.bit (Test.write q.tail ((t.same _
        (crest_pass first last (U := Z^(k+1)*v) (by ring))).2 (Replays.prior ?_ _)))
      exact ih (by omega) (by rw [Chart.add,show 1+(k+1-1)=k+2-1 by omega]; exact slot)

theorem Replays.runTo (k : Nat) (v : Int) (l : Chart) (eq : a=Z^k*v)
    (high : 0<k) (slot : q.advance (k-1)=l)
    (win : Primed t l v b) : Replays t (signal q a b) := by
  rw [eq]; exact atBlock high slot win

theorem Replays.enter (k : Nat) (v : Int) (l : Chart) (eq : a=Z^k*v)
    (high : 4<k) (slot : q.advance (k-1)=l)
    (win : Primed t l v b) : Replays t ((enterLane q).act (ray gain a b)) := by
  rw [eq,show Z^k*v=Z^4*(Z^(k-4)*v) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le high.le]]
  refine (t.same [] (entry_act q _ b)).2 (atBlock (by omega) ?_ win)
  rw [Chart.add,show 4+(k-4-1)=k-1 by omega,slot]

end Planar.Sieve
