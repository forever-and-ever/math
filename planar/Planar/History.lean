import Planar.Circuit

/-!
# Expanding the preceding words

The history records ordinary bits since the last pulse. A pulse can fire
only when this history ends in its required word. The physical matrix
consumes that entire suffix and the pulse at once.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- A query ending at the last digit of the synchronization word. -/
structure Test where
  /-- Alphabet of the nine fixed matrices. -/
  board : Board
  /-- Destination after reading the ordinary part of the delimiter. -/
  target : Vec2
  marked : Sees target (-ink)

namespace Key

/-- Ordinary letters extend the history. All other letters reset it. -/
def record (a : Key) (h : List Bool) :=
  match a with
  | .zero => h ++ [false]
  | .one => h ++ [true]
  | _ => []

/-- Physical letter for a bit. -/
def bit (b : Bool) : Key := if b then .one else .zero

theorem bit_pre (b : Bool) : (bit b).pre=[] := by cases b <;> rfl

theorem bit_record (b : Bool) (h : List Bool) : (bit b).record h=h++[b] := by cases b <;> rfl

theorem bit_act (d : Bool) (b : Board) (v : Vec2) :
    ((bit d).fire b).act v=(Pipe.cut (dye d)).act v := by
  rw [fire,Pipe.chain_act]
  cases d <;> exact Pipe.drain_zero _

theorem mem (a : Key) : a ∈ all := by cases a with
  | issue op => cases op <;> decide
  | _ => decide

/-- Small representatives of the marker residues, in units of ink. -/
def digit : Key → Int
  | .zero | .split | .arm => 0
  | .one | .bend | .veer | .exit => 1
  | .issue _ => -1

theorem exact_digit (a : Key) : P ∣ ink*a.digit-a.tag := by
  cases a with
  | issue op => cases op <;> decide
  | _ => decide

theorem small (a : Key) : -2 ≤ a.digit ∧ a.digit ≤ 2 := by
  cases a with
  | issue op => cases op <;> decide
  | _ => decide

end Key

/-- A reconstruction of one word with a budget on the expanded length. -/
inductive Hit (t : Test) : Nat → List Bool → Vec2 → Prop
  | done {h v n} (ready : Key.stop <:+ h) (line : SameLine v t.target) : Hit t n h v
  | step {m n h v} (a : Key) (ready : a.pre <:+ h) (lt : m<n)
      (tail : Hit t m (a.record h) ((a.fire t.board).act v)) : Hit t n h v

/-- The observed digit, normalized and constrained to an unambiguous interval. -/
structure Reads (v : Vec2) (d : Int) : Prop where
  sees : Sees v (ink*d)
  lo : -2500 ≤ d
  hi : d ≤ 30000

variable {t : Test} {h : List Bool} {v w : Vec2} {d e : Int} {n : Nat}

theorem Sees.adjust {g : Int} (s : Sees v g) (eq : P ∣ e-g) : Sees v e := by
  obtain ⟨x,y,hy,old,same⟩ := s
  refine ⟨x,y,hy,?_,same⟩
  rw [show x-e*y=x-g*y-(e-g)*y by ring]
  exact dvd_sub old (dvd_mul_of_dvd_left eq y)

theorem Reads.unique (s : Reads v d) (k : Reads v e) : d=e := by
  have eq := s.sees.digit k.sees
  rw [← mul_sub] at eq
  have div := (codingPrime_isPrime.int_dvd_mul eq).resolve_left (by decide : ¬P ∣ ink)
  obtain ⟨m,eq⟩ := div
  have h : d-e=51859*m := eq
  have := s.lo
  have := s.hi
  have := k.lo
  have := k.hi
  omega

theorem Hit.weaken {m : Nat} (run : Hit t n h v) (le : n≤m) : Hit t m h v := by
  cases run with
  | done ok endAt => exact .done ok endAt
  | step a ready lt tail => exact .step a ready (lt.trans_le le) tail

theorem Hit.transfer (run : Hit t n h v) (eq : SameLine v w) : Hit t n h w := by
  induction run generalizing w with
  | done p line => exact .done p (eq.symm.trans line)
  | step a p lt _ ih => exact .step a p lt (ih ((a.fire _).congruent eq))

theorem Hit.localAt (run : Hit t n h v) (nz : v.Nonzero) : LocalAt codingPrime v := by
  induction run with
  | done _ line => exact LocalAt.of_sameLine t.marked.live nz line
  | step a _ _ _ ih => exact (a.fire _).back nz (ih ((a.fire _).nz nz))

theorem Hit.peel (run : Hit t n h v) (s : Reads v d) :
    (d = -1 ∧ Key.stop <:+ h ∧ SameLine v t.target) ∨
    ∃ a : Key, d=a.digit ∧ a.pre <:+ h ∧ ∃ m<n, Hit t m (a.record h) ((a.fire t.board).act v) := by
  cases run with
  | done p line =>
    have seen := t.marked.same line
    exact .inl ⟨s.unique ⟨by simpa only [mul_neg_one] using seen,by decide,by decide⟩,p,line⟩
  | step a p lt tail =>
    have nz := s.sees.live.1
    have safe := tail.localAt ((a.fire _).nz nz)
    rw [Key.fire,Pipe.chain_act] at safe
    have tag := s.sees.cut.mp ((Key.action _ a).back ((Pipe.cut _).nz nz) safe)
    have obs := s.sees.adjust (e := ink*a.digit) (by
      rw [← sub_sub_sub_cancel_right _ _ a.tag]
      exact dvd_sub a.exact_digit tag)
    have small := a.small
    exact .inr ⟨a,s.unique ⟨obs,by omega,by omega⟩,p,_,lt,tail⟩

/-- Success given a bound on expanded length. -/
structure Flow where
  /-- Some word succeeds within this budget. -/
  within : Nat → Prop

/-- Success without an imposed budget. -/
def Flow.succeeds (a : Flow) := ∃ n, a.within n

namespace Test

/-- All continuations from a line with the given history. -/
def run (t : Test) (h : List Bool) (v : Vec2) : Flow := ⟨fun n => Hit t n h v⟩

theorem same (t : Test) (h : List Bool) (eq : SameLine v w) :
    (∀ n, Hit t n h v → Hit t n h w) ∧ ((t.run h w).succeeds → (t.run h v).succeeds) :=
  ⟨fun _ win => win.transfer eq,fun ⟨n,win⟩ => ⟨n,win.transfer eq.symm⟩⟩

theorem prepend {a : Key} (p : a.pre <:+ h) (win : (t.run (a.record h) ((a.fire t.board).act v)).succeeds) :
    (t.run h v).succeeds := by
  obtain ⟨n,hit⟩ := win
  exact ⟨n+1,.step a p (Nat.lt_succ_self n) hit⟩

theorem write (b : Bool) (win : (t.run (h++[b]) ((Pipe.cut (dye b)).act v)).succeeds) :
    (t.run h v).succeeds := by
  refine prepend (a := Key.bit b) ?_ ?_
  · rw [Key.bit_pre]; exact List.nil_suffix
  · rwa [Key.bit_act,Key.bit_record]

end Test
end Planar.Sieve
