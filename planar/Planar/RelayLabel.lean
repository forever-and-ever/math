import Planar.RelayStripe

/-!
# Finite colours on cuts

A clock identifies the step in progress. The clipping threshold is
high enough to recognise both exceptional plans and the cutoff between
the two packet alphabets. The markers are subsets of a six-element set.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

/-- The cursor and the saturated time before one tick. -/
abbrev Gauge (g : Scale) (target : ℕ) := Seat × Scale.Clock g × Fin (target+2)

/-- The stamp forgets everything the next tick cannot inspect. -/
def Note.gauge (a : Note) (g : Scale) (target : ℕ) (h : Within a.seat) : Gauge g target :=
  (⟨a.seat,h⟩,stamp g target a.age)

/-- The kind of plan, including whether it anticipates a pulse. -/
inductive Style
  | line (later : Bool)
  | launch
  | finish
  deriving DecidableEq, Fintype

namespace Plan

variable {g : Scale} {target i j k : ℕ} {r p q : Reel}

/-- Threshold for recording the absolute frame position. -/
def cap (target : ℕ) := 300*spanBeat + 2*target + 2

/-- The age from zero, with all sufficiently late values identified. -/
def date (target i : ℕ) : Fin (cap target + 1) :=
  ⟨min i (cap target),Nat.lt_succ_of_le (min_le_right ..)⟩

/-- The gate type. -/
def style : Plan g target → Style
  | .launch => .launch
  | .finish => .finish
  | .line r _ => .line r.later

/-- The register clock at a frame boundary. -/
def dial (p : Plan g target) (k : ℕ) : Option (Gauge g target) :=
  match p with
  | .line r h =>
    if before : k/2 ≤ r.last then some ((r.note (k/2)).gauge g target (h.seated before))
    else none
  | _ => none

/-- One finite colour. No register value is stored here. -/
abbrev Label (g : Scale) (target : ℕ) :=
  Style × Fin (cap target+1) × Fin 2 × Option (Gauge g target) × Set Packet × Prop

/-- Read the present packet and the end mark as well as the current clocks. -/
def label (p : Plan g target) (i : ℕ) : Label g target :=
  (p.style,date target i,⟨i%2,by omega⟩,p.dial i,{a | (i,a) ∈ p.cues},i = p.extent)

variable {a b : Plan g target}

theorem label_eq : a.label i = b.label j ↔
    a.style = b.style ∧ date target i = date target j ∧ i%2 = j%2 ∧
    a.dial i = b.dial j ∧ (∀ s, (i,s) ∈ a.cues ↔ (j,s) ∈ b.cues) ∧
    (i = a.extent ↔ j = b.extent) := by
  simp only [label,Prod.mk.injEq,Fin.mk.injEq,Set.ext_iff,Set.mem_setOf_eq,eq_iff_iff]

theorem dial_eq {old : Booked g target p} {fresh : Booked g target q}
    (hi : i/2 ≤ p.last) (hj : j/2 ≤ q.last) :
    (line p old).dial i = (line q fresh).dial j ↔
      (p.note (i/2)).At g target (q.note (j/2)).seat (q.note (j/2)).age := by
  simp only [dial,dif_pos hi,dif_pos hj,Option.some.injEq,Note.gauge,Prod.mk.injEq,
    Subtype.mk.injEq,Note.At]

theorem date_eq : date target i = date target j ↔
    i = j ∨ cap target ≤ i ∧ cap target ≤ j := by
  simp only [date,Fin.mk.injEq]
  omega

theorem late {x y : ℕ} (same : date target i = date target j)
    (bound : i ≤ x) (eq : x+j=y+i) :
    date target x = date target y ∧ (x < 72*spanBeat ↔ y < 72*spanBeat) := by
  rw [date_eq] at same ⊢
  unfold cap at same ⊢
  omega

end Plan

end Planar.Relay
