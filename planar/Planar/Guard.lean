import Planar.Spells

/-!
# Synchronizing headers

A proper prefix never authorizes a special matrix, even after
arbitrary changes to the payload of the preceding block. A complete
header determines the available specials.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

namespace Flag

/-- Headers of both kinds of blocks. -/
def all := [split,arm,bend,veer,exit,plain,Flag.seal,bar,full]

theorem listed (f : Flag) : f ∈ all := by cases f <;> decide

theorem short (f : Flag) : f.bits.length≤10 := by cases f <;> decide

/-- No special keyword is a suffix. -/
def isolated (h : List Bool) : Prop :=
  ¬ seal.bits <:+ h ∧ ¬ split.bits <:+ h ∧ ¬ arm.bits <:+ h ∧
  ¬ bend.bits <:+ h ∧ ¬ veer.bits <:+ h ∧ ¬ exit.bits <:+ h

instance (h : List Bool) : Decidable (isolated h) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Each bit is isolated when reached from the given history. -/
def quiet (h : List Bool) : List Bool → Bool
  | [] => true
  | b::l => decide (isolated h) && quiet (h++[b]) l

/-- All one- and two-bit payloads. -/
def pairs := [[false],[true],[false,false],[false,true],[true,false],[true,true]]

/-- A fresh history or a completed header and payload. -/
def Ready (h : List Bool) : Prop :=
  h=[] ∨ ∃ f : Flag, ∃ l ∈ pairs, (f.bits++l) <:+ h

variable {f g : Flag} {l h : List Bool}

theorem next (last : f.bits <:+ h) (a : Bool) : Ready (h++[a]) := by
  obtain ⟨l,rfl⟩ := last
  exact .inr ⟨f,[a],by cases a <;> decide,l,(List.append_assoc _ _ _).symm⟩

theorem both (last : f.bits <:+ h) (a b : Bool) : Ready (h++[a]++[b]) := by
  obtain ⟨l,rfl⟩ := last
  exact .inr ⟨f,[a,b],by cases a <;> cases b <;> decide,l,by simp⟩

private theorem longer (ok : isolated h) (len : 10≤h.length) (s : List Bool) :
    isolated (s++h) := by
  have tail (f : Flag) : f.bits <:+ s++h → f.bits <:+ h :=
    fun m => List.suffix_of_suffix_length_le m (List.suffix_append _ _) (f.short.trans len)
  exact ⟨mt (tail _) ok.1,mt (tail _) ok.2.1,mt (tail _) ok.2.2.1,
    mt (tail _) ok.2.2.2.1,mt (tail _) ok.2.2.2.2.1,mt (tail _) ok.2.2.2.2.2⟩

private theorem quiet_longer (l s h : List Bool) (len : 10≤h.length)
    (clear : quiet h l) : quiet (s++h) l := by
  induction l generalizing h with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a,u⟩ := Bool.and_eq_true_iff.mp clear
    rw [quiet,Bool.and_eq_true,decide_eq_true_eq,List.append_assoc]
    exact ⟨longer (of_decide_eq_true a) len s,ih _ (by simp; omega) u⟩

private def check (s : List Bool) :=
  decide (10≤s.length ∧ isolated s) && all.all fun g => quiet s g.bits

-- Check all pairs of headers with every possible payload in between.
set_option maxHeartbeats 4000000 in
private theorem clean : (all.all fun f => pairs.all fun l => check (f.bits++l)) := by
  decide +kernel

private theorem prior (f : Flag) (p : l ∈ pairs) :
    (10≤(f.bits++l).length ∧ isolated (f.bits++l)) ∧ ∀ g : Flag, quiet (f.bits++l) g.bits := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp clean f (listed _)) l p
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at c
  exact ⟨c.1,fun g => List.all_eq_true.mp c.2 _ (listed _)⟩

theorem Ready.safe (start : Ready h) : isolated h := by
  rcases start with rfl|⟨f,_,p,s,rfl⟩
  · decide
  · exact longer (prior f p).1.2 (prior f p).1.1 s

theorem Ready.quietBits (start : Ready h) : quiet h f.bits := by
  rcases start with rfl|⟨g,_,p,s,rfl⟩
  · cases f <;> decide
  · exact quiet_longer _ s _ (prior g p).1.1 ((prior g p).2 f)

private theorem distinct (one : f.bits <:+ g.bits) : f=g := by
  have good : (all.all fun a => all.all fun b => decide (a.bits <:+ b.bits → a=b)) := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp good f (listed _)) g (listed _)) one

theorem exclusive (one : f.bits <:+ h) (two : g.bits <:+ h) : f=g := by
  rcases le_total f.bits.length g.bits.length with le|le
  · exact distinct (List.suffix_of_suffix_length_le one two le)
  · exact (distinct (List.suffix_of_suffix_length_le two one le)).symm

end Flag

variable {t : Test} {h l : List Bool} {v w : Vec2} {d : Int} {n : Nat}

/-- Successful continuation immediately after a special operation. -/
abbrev Firing (t : Test) (n : Nat) (k : Key) (v : Vec2) :=
  Hit t n [] ((k.fire t.board).act v)

/-- Options left by a complete header and the observed digit. -/
inductive Reading (t : Test) (n : Nat) (h : List Bool) (v : Vec2) (d : Int) : Flag → Prop
  | bit {f} (b : Bool) (eq : d=if b then 1 else 0)
      (run : Hit t n (h++[b]) ((Pipe.cut (dye b)).act v)) : Reading t n h v d f
  | endMark (eq : d= -1) : Reading t n h v d .seal
  | split (eq : d=0) (run : Firing t n .split v) : Reading t n h v d .split
  | arm (eq : d=0) (run : Firing t n .arm v) : Reading t n h v d .arm
  | bend (eq : d=1) (run : Firing t n .bend v) : Reading t n h v d .bend
  | veer (eq : d=1) (run : Firing t n .veer v) : Reading t n h v d .veer
  | exit (eq : d=1) (run : Firing t n .exit v) : Reading t n h v d .exit

theorem Hit.reading {f : Flag} (run : Hit t n h v) (code : f.bits <:+ h)
    (seen : Reads v d) : Reading t n h v d f := by
  rcases run.peel seen with ⟨eq,ready,_⟩ | ⟨a,eq,ready,k,lt,tail⟩
  · rw [Flag.exclusive code (g := .seal) ready]
    exact .endMark eq
  · have go := tail.weaken lt.le
    cases a with
    | zero | one =>
      first
      | exact .bit false eq (by rw [← Key.bit_act]; exact go)
      | exact .bit true eq (by rw [← Key.bit_act]; exact go)
    | issue _ => rw [Flag.exclusive code (g := .seal) ready]; exact .endMark eq
    | split => rw [Flag.exclusive code (g := .split) ready]; exact .split eq go
    | arm => rw [Flag.exclusive code (g := .arm) ready]; exact .arm eq go
    | bend => rw [Flag.exclusive code (g := .bend) ready]; exact .bend eq go
    | veer => rw [Flag.exclusive code (g := .veer) ready]; exact .veer eq go
    | exit => rw [Flag.exclusive code (g := .exit) ready]; exact .exit eq go

theorem Hit.alone (run : Hit t n h v) (seen : Reads v d) (quiet : Flag.isolated h) :
    ∃ b : Bool, d=(if b then 1 else 0) ∧ Hit t n (h++[b]) ((Pipe.cut (dye b)).act v) := by
  rcases run.peel seen with done | ⟨a,eq,ready,k,lt,tail⟩
  · exact False.elim (quiet.1 done.2.1)
  · cases a with
    | zero => exact ⟨false,eq,by rw [← Key.bit_act]; exact tail.weaken lt.le⟩
    | one => exact ⟨true,eq,by rw [← Key.bit_act]; exact tail.weaken lt.le⟩
    | issue _ => exact False.elim (quiet.1 ready)
    | split => exact False.elim (quiet.2.1 ready)
    | arm => exact False.elim (quiet.2.2.1 ready)
    | bend => exact False.elim (quiet.2.2.2.1 ready)
    | veer => exact False.elim (quiet.2.2.2.2.1 ready)
    | exit => exact False.elim (quiet.2.2.2.2.2 ready)

theorem Hit.sweep (hit : Hit t n h v) (code : Flag.quiet h l)
    (data : Spells v (l.map dye) w) : Hit t n (h++l) w := by
  induction l generalizing v h with
  | nil => simpa only [List.append_nil] using hit.transfer data.drop
  | cons b l ih =>
    obtain ⟨e,next⟩ := Bool.and_eq_true_iff.mp code
    cases data with
    | cons seen step tail =>
      have read : Reads v (if b then 1 else 0) :=
        ⟨by simpa only [dye,mul_ite,mul_one,mul_zero] using seen,by split <;> decide,by split <;> decide⟩
      obtain ⟨d,eq,go⟩ := hit.alone read (of_decide_eq_true e)
      obtain rfl : b=d := by cases b <;> cases d <;> first | rfl | contradiction
      rw [← List.singleton_append,← List.append_assoc]
      exact ih (go.transfer step) next tail

end Planar.Sieve
