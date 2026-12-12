import Planar.LoadPath

/-!
# A clock with two label dials

At time zero the dials carry consecutive nodes. Copy the second into
the first, check equality, then write the next node on the second. At
all times one dial determines the stroke. Writing needs only optional
increments: both half-cycles are longer than the respective dial.
-/

namespace Planar.Shuttle

/-- One period of the writing clock. -/
abbrev period := 2839417
/-- First dial modulus. -/
abbrev blue := 601885
/-- Second dial modulus. -/
abbrev red := 613561
/-- The instant when the first dial takes over. -/
abbrev handoff := 1400000

private def tag : Task → Nat
  | .raiseTwo => 0
  | .raiseThree => 1
  | .takeTwo => 2
  | .takeThree => 3
  | .testTwo => 4
  | .testThree => 5

namespace Node

/-- The finite part of the control graph. -/
def Fits : Node → Prop
  | .enter s | .turn s => s≤278
  | .body t r m i => t≤278 ∧ m<r.cycle ∧ i<r.width

/-- Consecutive groups share an instruction field. Zero is reserved for
the exterior of the program. -/
def code : Node → Nat
  | .enter s => 1+s
  | .turn t => 300+t
  | .body t r m i => 600+t+300*(tag r+6*(r.width*m+i))

private theorem short {r : Task} {m i : Nat} (g : m<r.cycle) (l : i<r.width) :
    r.width*m+i<200 := by
  cases r <;> simp only [Task.cycle,Task.width,Task.extra,Task.gain,Task.quota] at g l ⊢ <;> omega

private theorem tagged (r : Task) : tag r<6 := by cases r <;> decide

theorem size {p : Node} (h : p.Fits) : 0<p.code ∧ p.code<blue := by
  cases p with
  | enter s | turn s => simp only [code,Fits,blue] at h ⊢; omega
  | body t r m i =>
    obtain ⟨small,g,l⟩ := h
    have := short g l
    have := tagged r
    simp only [code,blue]
    omega

variable {p q : Node}

private theorem distinct {r s : Task} (h : tag r=tag s) : r=s := by
  cases r <;> cases s <;> first | rfl | contradiction

theorem unique (left : p.Fits) (right : q.Fits) (same : p.code=q.code) : p=q := by
  cases p <;> cases q <;> simp only [Fits,code] at left right same
  all_goals try solve | congr 1 <;> omega
  rename_i t r m i u s n j
  have := tagged r
  have := tagged s
  have hr := left.2.2
  have hs := right.2.2
  obtain rfl : r=s := distinct (by omega)
  have key : r.width*m+i=r.width*n+j := by omega
  have parts : m=n ∧ i=j := by
    cases r <;> simp only [Task.width,Task.extra,Task.gain,Task.quota] at hr hs key <;> omega
  rw [show t=u by omega,parts.1,parts.2]

theorem next {g} (ok : p.Fits) (edge : Arc p q g) : q.Fits := by
  cases edge with
  | @start s t r small _ => exact ⟨small,r.positive,r.room⟩
  | work less => exact ⟨ok.1,ok.2.1,less⟩
  | @repeatGroup _ r _ _ _ => exact ⟨ok.1,Nat.mod_lt _ r.positive,by have := r.room; omega⟩
  | turn => exact ok.1
  | pump | home => exact ok

end Node

/-- Accepted pairs at a handover between two nodes. -/
inductive Pair : Nat → Nat → Check → Prop
  | start : Pair 0 (Node.enter 1).code .free
  | step {p q g} (fit : p.Fits) (arc : Arc p q g) : Pair p.code q.code g
  | finish : Pair (Node.enter 278).code 0 .free

/-- Which label dial, if any, to increment. -/
inductive Pen
  | still | first | second
  deriving DecidableEq

/-- Three simultaneous residues. -/
structure Board where
  /-- Time. -/
  t : Nat
  /-- First label. -/
  i : Nat
  /-- Second label. -/
  j : Nat
  deriving DecidableEq

namespace Board

/-- Bounds on the three dials. -/
def Small (b : Board) := b.t<period ∧ b.i<blue ∧ b.j<red

/-- Check an edge at zero and exact copying at the handoff. -/
structure Site (b : Board) (g : Check) : Prop where
  bounded : b.Small
  edge : b.t=0 → Pair b.i b.j g
  plain : b.t≠0 → g=.free
  copy : b.t=handoff → b.i=b.j

/-- The dial currently in charge. -/
def reading (b : Board) := if b.t<handoff then b.j else b.i

/-- A choice of stroke and pen determined by the current dials. -/
def Permit (b : Board) (s : Side) (p : Pen) :=
  (∃ q : Node, q.Fits ∧ b.reading=q.code ∧ s=q.side) ∧
  (b.t<handoff → p≠.second) ∧ (handoff≤b.t → p≠.first)

/-- One clock tick. -/
def tick (b : Board) (p : Pen) : Board :=
  ⟨(b.t+1)%period, (b.i+if p=.first then 1 else 0)%blue,
    (b.j+if p=.second then 1 else 0)%red⟩

/-- Initial dials. -/
def first : Board := ⟨0,0,(Node.enter 1).code⟩

/-- The unique accepting dial setting. -/
def last : Board := ⟨0,(Node.enter 278).code,0⟩

theorem firstSite : first.Site .free := ⟨by change 0<period ∧ 0<blue ∧ (Node.enter 1).code<red; decide,
  fun _ => .start,fun _ => rfl,fun h => (by contradiction)⟩

theorem lastSite : last.Site .free := ⟨by change 0<period ∧ (Node.enter 278).code<blue ∧ 0<red; decide,
  fun _ => .finish,fun _ => rfl,fun h => (by contradiction)⟩

end Board
end Planar.Shuttle
