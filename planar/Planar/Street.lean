import Planar.Calls

/-!
# Three translations in a periodic table

Every fourth slot is a row. Four slots up preserves a column. A
single-slot move descends into a crossing, and a column move can only
write in its middle. The input column for the halt state alone extends
to a full counter stride: walking up that column performs cleanup.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

/-- The input column for a state. -/
def input (s : Nat) := 12+12*s

/-- Each contraction has its own interval of key columns. -/
def origin : Ratio → Nat
  | .half => 240000 | .third => 264000 | .two => 288000 | .three => 312000

/-- Pitch which the contraction reduces to twelve. -/
def pitch : Ratio → Nat
  | .half => 24 | .third => 36 | .two => 30 | .three => 20

/-- Key for one operation and destination. -/
def key (r : Ratio) (s : Nat) := origin r+pitch r*s

/-- Arrival by tests alone. -/
abbrev goal : Nat := 360000

/-- Last row used by the finite graph. -/
abbrev last : Nat := 1000000000

/-- Number of slots per logical counter. -/
abbrev slots : Nat := 100000000000

/-- Crossing index. -/
def lane (s d : Nat) := 400000*s+d

variable {s t x i c d l : Nat}

theorem input_bound (h : s≤278) : 0 < input s ∧ input s≤3348 ∧ 2 ∣ input s := by
  unfold input; omega

theorem key_bound (r : Ratio) (h : s≤278) :
    240000 ≤ key r s ∧ key r s ≤ 321008 ∧ 2 ∣ key r s := by
  cases r <;> simp only [key,origin,pitch] <;> omega

theorem key_unique {r p : Ratio} (h : s≤278) (k : t≤278) (eq : key r s=key p t) :
    r=p ∧ s=t := by
  cases r <;> cases p <;> simp [key,origin,pitch] at eq ⊢ <;> omega

/-- One enabled arithmetic instruction preceded by tests, or the
destination label reached by tests alone. -/
def Request (x s d : Nat) : Prop :=
  (d=goal ∧ Tests x s 1) ∨
    ∃ e ∈ fixedProgram.edges, ∃ r, ratio e.instruction=some r ∧
      Tests x s e.source ∧ Enabled x e ∧ d=key r e.target

theorem Request.bound (h : Request x s d) :
    240000 ≤ d ∧ d ≤ goal ∧ 2 ∣ d := by
  rcases h with ⟨rfl,_⟩|⟨e,he,r,_,_,_,rfl⟩
  · decide
  · have := key_bound r (Network.bounds he).2.1
    unfold goal; omega

theorem Request.periodic : Request (x+30) s d ↔ Request x s d := by
  constructor
  · rintro (⟨rfl,tests⟩|⟨e,he,r,m,tests,on,rfl⟩)
    · exact .inl ⟨rfl, Tests.periodic.mp tests⟩
    · exact .inr ⟨e,he,r,m,Tests.periodic.mp tests,(Enabled.periodic he).mp on,rfl⟩
  · rintro (⟨rfl,tests⟩|⟨e,he,r,m,tests,on,rfl⟩)
    · exact .inl ⟨rfl,Tests.periodic.mpr tests⟩
    · exact .inr ⟨e,he,r,m,Tests.periodic.mpr tests,(Enabled.periodic he).mpr on,rfl⟩

/-- One open crossing. -/
structure Open (x i s d : Nat) : Prop where
  id : i=lane s d
  small : s≤278
  enabled : Request x s d

theorem Open.periodic : Open (x+30) i s d ↔ Open x i s d :=
  ⟨fun h => ⟨h.id,h.small,Request.periodic.mp h.enabled⟩,
   fun h => ⟨h.id,h.small,Request.periodic.mpr h.enabled⟩⟩

theorem Open.unique (a : Open x i s c) (b : Open x i t d) : s=t ∧ c=d := by
  have p := a.id
  have q := b.id
  have h := a.enabled.bound
  have k := b.enabled.bound
  unfold lane at p q
  unfold goal at h k
  omega

theorem Open.bounded (a : Open x i s c) : 8*i+4≤last := by
  have eq := a.id
  have h := a.enabled.bound
  have := a.small
  unfold lane at eq
  unfold goal at h
  unfold last; omega

/-- Only isolated even columns are open on a row. -/
def High (c : Nat) : Prop :=
  (∃ q ≤ 278, c=input q) ∨ (∃ r, ∃ q ≤ 278, c=key r q) ∨ c=goal

/-- A position in the table. The two single-column gates of crossing i
are at 8i+3 and 8i+1. Only slot 8i+2 admits consecutive columns. -/
structure Site (x l c : Nat) : Prop where
  slot : l<slots
  lo : 0<c
  hi : c≤goal
  lanes : l%8≤4
  across : l%4=0 → High c
  ridge : last<l → l%4=0 ∧ c=input 278
  enter : ∀ i, l=8*i+3 → ∃ s d, Open x i s d ∧ c=input s
  leave : ∀ i, l=8*i+1 → ∃ s, Open x i s c

theorem Site.periodic : Site (x+30) l c ↔ Site x l c := by
  constructor
  · intro h
    refine ⟨h.slot,h.lo,h.hi,h.lanes,h.across,h.ridge,?_,?_⟩
    · intro i eq
      obtain ⟨q,d,o,m⟩ := h.enter i eq
      exact ⟨q,d,Open.periodic.mp o,m⟩
    · intro i eq
      obtain ⟨q,o⟩ := h.leave i eq
      exact ⟨q,Open.periodic.mp o⟩
  · intro h
    refine ⟨h.slot,h.lo,h.hi,h.lanes,h.across,h.ridge,?_,?_⟩
    · intro i eq
      obtain ⟨q,d,o,m⟩ := h.enter i eq
      exact ⟨q,d,Open.periodic.mpr o,m⟩
    · intro i eq
      obtain ⟨q,o⟩ := h.leave i eq
      exact ⟨q,Open.periodic.mpr o⟩

theorem Site.even (h : Site x l c) (outside : l%8≠2) : 2 ∣ c := by
  rcases (by have := h.lanes; omega : l%4=0 ∨ l=8*(l/8)+3 ∨ l=8*(l/8)+1) with a|a|a
  · rcases h.across a with ⟨q,b,rfl⟩ | ⟨r,q,b,rfl⟩ | rfl
    · exact (input_bound b).2.2
    · exact (key_bound r b).2.2
    · decide
  · obtain ⟨_,_,o,rfl⟩ := h.enter _ a
    exact (input_bound o.small).2.2
  · obtain ⟨_,o⟩ := h.leave _ a
    exact o.enabled.bound.2.2

end Planar.Street
