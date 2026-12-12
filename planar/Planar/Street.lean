import Planar.Interpreter

/-!
# Three translations and one periodic set

An address has a slot and a column. Slots 4r are highways. For edge i only
slots 8i+1, 8i+2 and 8i+3 are open between the highways. The first and last
are single gates; in the middle one can advance columns. The four-slot row
move cannot connect the editing lanes of two different edges. The counter value determines which gates are open.
-/

namespace Planar.Street
open Mortality OneCounter Compiler FixedForward Sieve

/-- The six operations after a transition has been selected. -/
inductive Job | cut (r : Ratio) | add (advance : Bool) deriving DecidableEq, Repr

/-- Opcode of an edge of the reversed machine. -/
def job : Instruction → Job
  | .divideTwoOdd => .cut .half
  | .divideThreeTwo => .cut .third
  | .contractTwo => .cut .two
  | .contractThree => .cut .three
  | .increment => .add true
  | .congruenceTest _ _ => .add false

/-- Counter update on the domain of an instruction. -/
def Job.effect : Job → Nat → Nat → Prop
  | .cut r, x, y => r.den*(y+1)=r.num*(x+1)
  | .add false, x, y => y=x
  | .add true, x, y => y=x+1

theorem Job.unique {o : Job} {x y z : Nat} (a : o.effect x y) (b : o.effect x z) : y=z := by
  cases o with
  | cut r => cases r <;> simp only [effect, Ratio.den, Ratio.num] at a b <;> omega
  | add k => cases k <;> simp only [effect] at a b <;> omega

theorem effect {e : Edge Nat} {x y : Nat} (he : e ∈ fixedProgram.edges)
    (h : e.instruction.evaluate x = some y) : (job e.instruction).effect x y := by
  have support := fixedEdge_supported he
  generalize e.instruction = op at support h ⊢
  cases support <;> simp [Instruction.evaluate, job, Job.effect, Ratio.den, Ratio.num] at h ⊢ <;> omega

/-- Command columns. The factor twelve makes every output pitch integral and even. -/
def input (q : Nat) := 12+12*q

/-- Start of the operation's private interval. -/
def Job.origin : Job → Nat
  | .cut .half => 240000 | .cut .third => 264000 | .cut .two => 288000
  | .cut .three => 312000 | .add false => 336000 | .add true => 360000

/-- Pitch before the operation, chosen so that it becomes twelve afterwards. -/
def Job.pitch : Job → Nat
  | .cut .half => 24 | .cut .third => 36 | .cut .two => 30 | .cut .three => 20
  | .add _ => 12

/-- Key naming both an operation and its destination. -/
def Job.key (o : Job) (q : Nat) := o.origin+o.pitch*q

theorem input_bound {q : Nat} (h : q ≤ 278) : 0 < input q ∧ input q ≤ 3348 ∧ 2 ∣ input q := by
  unfold input
  omega

theorem key_bound (o : Job) {q : Nat} (h : q ≤ 278) :
    240000 ≤ o.key q ∧ o.key q ≤ 370008 ∧ 2 ∣ o.key q := by
  cases o with
  | cut r => cases r <;> simp only [Job.key, Job.origin, Job.pitch] <;> omega
  | add k => cases k <;> simp only [Job.key, Job.origin, Job.pitch] <;> omega

private theorem gap (o : Job) {q : Nat} (h : q ≤ 278) :
    o.origin ≤ o.key q ∧ o.key q < o.origin+24000 ∧ o.origin%24000=0 := by
  have pitch : o.pitch*q < 24000 := by
    cases o with
    | cut r => cases r <;> simp only [Job.pitch] <;> omega
    | add k => cases k <;> simp only [Job.pitch] <;> omega
  refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left pitch _, ?_⟩
  cases o with
  | cut r => cases r <;> decide
  | add k => cases k <;> decide

private theorem origin_unique {a b : Job} (h : a.origin=b.origin) : a=b := by
  let read : Nat → Job
    | 240000 => .cut .half | 264000 => .cut .third | 288000 => .cut .two
    | 312000 => .cut .three | 336000 => .add false | _ => .add true
  have inv (o : Job) : read o.origin = o := by
    cases o with
    | cut r => cases r <;> rfl
    | add k => cases k <;> rfl
  exact (inv a).symm.trans ((congrArg read h).trans (inv b))

theorem key_unique {a b : Job} {q s : Nat} (hq : q≤278) (hs : s≤278) (eq : a.key q=b.key s) :
    a=b ∧ q=s := by
  have ha := gap a hq
  have hb := gap b hs
  obtain rfl := origin_unique (by omega : a.origin=b.origin)
  have pos : 0 < a.pitch := by
    cases a with
    | cut r => cases r <;> decide
    | add k => cases k <;> decide
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)⟩

/-- An indexed, enabled program edge. -/
structure Open (x i : Nat) (e : Edge Nat) : Prop where
  atRow : fixedProgram.edges[i]? = some e
  enabled : ∃ y, e.instruction.evaluate x = some y

theorem Open.mem {x i : Nat} {e : Edge Nat} (h : Open x i e) : e ∈ fixedProgram.edges :=
  List.mem_of_getElem? h.atRow

theorem Open.cycle {x i : Nat} {e : Edge Nat} : Open (x+30) i e ↔ Open x i e := by
  by_cases idx : fixedProgram.edges[i]? = some e
  · have support := fixedEdge_supported (List.mem_of_getElem? idx)
    have iff : (∃ y, e.instruction.evaluate (x+30) = some y) ↔ ∃ y, e.instruction.evaluate x = some y := by
      generalize e.instruction = op at support ⊢
      cases support <;> simp [Instruction.evaluate] <;> omega
    exact ⟨fun h => ⟨idx, iff.mp h.enabled⟩, fun h => ⟨idx, iff.mpr h.enabled⟩⟩
  · exact ⟨fun h => False.elim (idx h.atRow), fun h => False.elim (idx h.atRow)⟩

/-- Legal columns on a highway. -/
def High (c : Nat) : Prop :=
  (∃ q ≤ 278, c=input q) ∨ ∃ (o : Job) (q : Nat), q ≤ 278 ∧ c=o.key q

/-- The physical mask in slot and column coordinates. -/
structure Site (x l c : Nat) : Prop where
  slot : l ≤ 3200
  lo : 0 < c
  hi : c ≤ 370008
  lanes : l%8 ≤ 4
  across : l%4=0 → High c
  enter : ∀ i, l=8*i+1 → ∃ e, Open x i e ∧ c=input e.source
  leave : ∀ i, l=8*i+3 → ∃ e, Open x i e ∧ c=(job e.instruction).key e.target

theorem Site.periodic {x l c : Nat} : Site (x+30) l c ↔ Site x l c := by
  constructor
  · intro h
    refine ⟨h.slot, h.lo, h.hi, h.lanes, h.across, ?_, ?_⟩
    · intro i eq
      obtain ⟨e, openAt, src⟩ := h.enter i eq
      exact ⟨e, Open.cycle.mp openAt, src⟩
    · intro i eq
      obtain ⟨e, openAt, dst⟩ := h.leave i eq
      exact ⟨e, Open.cycle.mp openAt, dst⟩
  · intro h
    refine ⟨h.slot, h.lo, h.hi, h.lanes, h.across, ?_, ?_⟩
    · intro i eq
      obtain ⟨e, openAt, src⟩ := h.enter i eq
      exact ⟨e, Open.cycle.mpr openAt, src⟩
    · intro i eq
      obtain ⟨e, openAt, dst⟩ := h.leave i eq
      exact ⟨e, Open.cycle.mpr openAt, dst⟩

theorem Site.even {x l c : Nat} (h : Site x l c) (outside : l%8 ≠ 2) : 2 ∣ c := by
  rcases (by have := h.lanes; omega : l%4=0 ∨ l=8*(l/8)+1 ∨ l=8*(l/8)+3) with a | a | a
  · rcases h.across a with ⟨q, b, rfl⟩ | ⟨o, q, b, rfl⟩
    · exact (input_bound b).2.2
    · exact (key_bound o b).2.2
  · obtain ⟨e, he, rfl⟩ := h.enter _ a
    exact (input_bound (Network.program_bounds he.mem).1).2.2
  · obtain ⟨e, he, rfl⟩ := h.leave _ a
    exact (key_bound _ (Network.program_bounds he.mem).2.1).2.2

end Planar.Street
