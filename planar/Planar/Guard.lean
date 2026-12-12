import Planar.Spells

/-!
# Synchronizing headers

Inside a six-bit header no special can fire, even if the previous
pulse changed a bit. At the block boundary the header determines
the available specials. This is a consequence of the matrices,
not a restriction on the input language.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

namespace Flag

/-- Enumeration for checking overlaps between consecutive headers. -/
def all := [ray,pair,split,Flag.seal,bar,full,zero]

theorem listed (f : Flag) : f ∈ all := by cases f <;> decide

/-- No special is enabled by this history and digit. -/
def isolated (h : List Bool) (d : Int) : Prop :=
  ¬ ray.bits <:+ h ∧ ¬ pair.bits <:+ h ∧ ¬ split.bits <:+ h ∧ ¬ seal.bits <:+ h ∧
    (zero.bits <:+ h → d=0)

instance (h : List Bool) (d : Int) : Decidable (isolated h d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Each bit is isolated when reached from the given history. -/
def quiet (h : List Bool) : List Bool → Bool
  | [] => true
  | b::l => decide (isolated h (if b then 1 else 0)) && quiet (h++[b]) l

/-- Before a fresh block, only the previous block matters. -/
def Ready (f : Flag) (h : List Bool) : Prop :=
  h=[] ∨ ∃ g : Flag, ∃ b : Bool, (g=zero ↔ f=zero) ∧ (g.bits++[b]) <:+ h

theorem Ready.next {h : List Bool} {f g : Flag} {b : Bool}
    (last : f.bits <:+ h) (same : f=zero ↔ g=zero) : g.Ready (h++[b]) := by
  obtain ⟨l,rfl⟩ := last
  exact .inr ⟨f,b,same,l,List.append_assoc _ _ _ |>.symm⟩

private theorem quiet_longer (l s h : List Bool) (len : 6≤h.length)
    (clear : quiet h l) : quiet (s++h) l := by
  induction l generalizing h with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨a,u⟩ := Bool.and_eq_true_iff.mp clear
    have ok := of_decide_eq_true a
    have tail (f : Flag) : f.bits <:+ s++h → f.bits <:+ h :=
      fun m => List.suffix_of_suffix_length_le m (List.suffix_append _ _) (by rwa [size])
    rw [quiet,Bool.and_eq_true,decide_eq_true_eq,List.append_assoc]
    exact ⟨⟨mt (tail _) ok.1,mt (tail _) ok.2.1,mt (tail _) ok.2.2.1,
      mt (tail _) ok.2.2.2.1,fun z => ok.2.2.2.2 (tail _ z)⟩,
      ih _ (by simp; omega) u⟩

theorem Ready.quietBits {h : List Bool} {f : Flag} (start : f.Ready h) :
    quiet h f.bits := by
  rcases start with rfl|⟨g,b,same,l,rfl⟩
  · cases f <;> decide
  · have allPairs : all.all (fun f => all.all (fun g =>
        decide (g=zero ↔ f=zero) == false ||
          (quiet (g.bits++[false]) f.bits && quiet (g.bits++[true]) f.bits))) := by
      decide +kernel
    have chosen := List.all_eq_true.mp (List.all_eq_true.mp allPairs f (listed _)) g (listed _)
    simp [same] at chosen
    refine quiet_longer _ _ _ (by simp [size]) ?_
    cases b with
    | false => exact chosen.1
    | true => exact chosen.2

theorem exclusive {f g : Flag} {h : List Bool} (one : f.bits <:+ h) (two : g.bits <:+ h) :
    f=g := by
  obtain ⟨l,e⟩ := List.suffix_of_suffix_length_le one two (by simp [size])
  have len := congrArg List.length e
  have nil : l=[] := by simpa [size] using len
  have same : f.bits=g.bits := by simpa [nil] using e
  cases f <;> cases g <;> first | rfl | exact absurd same (by decide)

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
  | fork (eq : d=0) (run : Firing t n .split v) : Reading t n h v d .split
  | reflect (eq : d=1) (run : Firing t n .mirror v) : Reading t n h v d .ray
  | test (eq : d= -1) (run : Firing t n .test v) : Reading t n h v d .ray
  | arm (eq : d=1) (guard : Key.arm.pre <:+ h)
      (run : Firing t n .arm v) : Reading t n h v d .zero
  | pair (eq : d= -1) (run : Firing t n .pair v) : Reading t n h v d .pair
  | triple (eq : d=1) (run : Firing t n .triple v) : Reading t n h v d .zero

theorem arm_suffix {h : List Bool} (ok : Key.arm.pre <:+ h) : Flag.zero.bits <:+ h :=
  List.IsSuffix.trans (by decide) ok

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
    | split => rw [Flag.exclusive code (g := .split) ready]; exact .fork eq go
    | mirror => rw [Flag.exclusive code (g := .ray) ready]; exact .reflect eq go
    | test => rw [Flag.exclusive code (g := .ray) ready]; exact .test eq go
    | arm => rw [Flag.exclusive code (arm_suffix ready)]; exact .arm eq ready go
    | pair => rw [Flag.exclusive code (g := .pair) ready]; exact .pair eq go
    | triple => rw [Flag.exclusive code (g := .zero) ready]; exact .triple eq go

theorem Hit.alone (run : Hit t n h v) (seen : Reads v d) (quiet : Flag.isolated h d) :
    ∃ b : Bool, d=(if b then 1 else 0) ∧ Hit t n (h++[b]) ((Pipe.cut (dye b)).act v) := by
  rcases run.peel seen with done | ⟨a,eq,ready,k,lt,tail⟩
  · exact False.elim (quiet.2.2.2.1 done.2.1)
  · cases a with
    | zero => exact ⟨false,eq,by rw [← Key.bit_act]; exact tail.weaken lt.le⟩
    | one => exact ⟨true,eq,by rw [← Key.bit_act]; exact tail.weaken lt.le⟩
    | split => exact False.elim (quiet.2.2.1 ready)
    | mirror | test => exact False.elim (quiet.1 ready)
    | pair => exact False.elim (quiet.2.1 ready)
    | issue _ => exact False.elim (quiet.2.2.2.1 ready)
    | arm =>
      have bad := quiet.2.2.2.2 (arm_suffix ready)
      exact False.elim (by rw [eq] at bad; contradiction)
    | triple =>
      have bad := quiet.2.2.2.2 ready
      exact False.elim (by rw [eq] at bad; contradiction)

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
