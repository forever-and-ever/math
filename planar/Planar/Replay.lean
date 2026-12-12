import Planar.Choosing

/-! # Constructing words in the seven-bit alphabet

The converse constructions need no residue hypotheses. A successful suffix
already forces integrality at each earlier point of the prescribed word.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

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

theorem read_header (q : Chart) (s v b : Int) :
    SameLine (readBits q.flag.bits (signal q s (Z*v) b)) (crest q s v b) := by
  refine (read_same _ ?_).trans (prefix_line _ (q.tag*b+s*v) b)
  rw [signal,wire,wrap,List.length_map,Flag.size,q.enters,Z]
  exact scaled (s := P) (by decide) (by ring) rfl

variable {t : Test} {q l : Chart} {s a b v u : Int} {k : Nat} {w : Vec2}

theorem Replays.prior {v : Vec2} (win : Replays t v) (h : List Bool) :
    (t.run h v).succeeds := by
  obtain ⟨n,hit⟩ := win
  exact ⟨n,by simpa using Test.extend hit h⟩

/-- Supply the header, but keep its bits available as a guard. -/
def Primed (t : Test) (q : Chart) (s v b : Int) :=
  (t.run q.flag.bits (crest q s v b)).succeeds

theorem Primed.fire (key : Key) (guard : key.pre=q.flag.bits)
    (line : SameLine ((key.fire t.board).act (crest q s v b)) w)
    (win : Replays t w) : Primed t q s v b :=
  Test.prepend (a := key) (by rw [guard]) ((t.same _ line).2 (win.prior _))

theorem Primed.pass (bit : Bool) (eq : s*v+dye q.bit*b=dye bit*b+s*u)
    (win : Replays t (signal (q.advance 1) s u b)) : Primed t q s v b :=
  Test.write bit ((t.same _ (crest_pass eq)).2 (win.prior _))

theorem Primed.arm (line : SameLine ((Key.arm.fire t.board).act (crest .c ink v b)) w)
    (win : Replays t w) : Primed t .c ink (Z*v) b := by
  refine Test.write false ((t.same _ (crest_same .c ink (Z*v) b)).2 ?_)
  refine Test.prefix_bits Flag.zero.bits _ ((t.same _ (read_header .c ink v b)).2 ?_)
  exact Test.prepend (a := .arm) (by decide) ((t.same _ line).2 (win.prior _))

theorem Replays.atBlock (high : 0<k) (slot : q.advance (k-1)=l)
    (win : Primed t l s v b) : Replays t (signal q s (Z^k*v) b) := by
  induction k generalizing q with
  | zero => omega
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    refine Test.prefix_bits q.flag.bits _ ((t.same _ (read_header q s _ _)).2 ?_)
    cases k with
    | zero =>
      rw [Nat.sub_self,Chart.begin] at slot
      rw [List.nil_append,pow_zero,one_mul,slot]
      exact win
    | succ k =>
      refine Test.write q.bit ((t.same _ (crest_same _ _ _ _)).2 (Replays.prior ?_ _))
      exact ih (by omega) (by rw [Chart.add,show 1+(k+1-1)=k+2-1 by omega]; exact slot)

theorem Replays.runTo (k : Nat) (v : Int) (l : Chart) (eq : a=Z^k*v)
    (high : 0<k) (slot : q.advance (k-1)=l)
    (win : Primed t l s v b) : Replays t (signal q s a b) := by
  rw [eq]; exact atBlock high slot win

theorem Replays.enter (k : Nat) (v : Int) (l : Chart) (eq : a=Z^k*v)
    (high : 4<k) (slot : q.advance (k-1)=l)
    (win : Primed t l s v b) : Replays t ((enterLane q).act (ray s a b)) := by
  rw [eq,show Z^k*v=Z^4*(Z^(k-4)*v) by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le high.le]]
  refine (t.same [] (entry_act q s _ b)).2 (atBlock (by omega) ?_ win)
  rw [Chart.add,show 4+(k-4-1)=k-1 by omega,slot]

theorem Replays.arm (k : Nat) (v : Int) (eq : a=Z^k*v) (high : 5<k)
    (win : Replays t ((enterLane (.q 0)).act (ray ink (v-b) v))) :
    Replays t ((enterLane .c).act (ray ink a b)) :=
  enter (k-1) (Z*v) .c (by rw [← mul_assoc,← pow_succ,show k-1+1=k by omega,eq])
    (by omega) rfl (.arm (arm_action _ _ _) win)

end Planar.Sieve
