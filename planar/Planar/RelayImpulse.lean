import Planar.RelayPosts

/-!
# Firing the two halves of an isolated impulse

The first and second trains begin in adjacent columns. For a late
delivery they are both advanced far enough to be requested by live
records. Their displacement from the event depends on the pin
column, not on which packet uses the pin.
-/

namespace Planar.Relay
open Shuttle.Scale
open MatrixMortality.HeptagonalRelay (Packet)
open Shuttle (Scale)

/-- Impulses requested at a single anchor time. -/
inductive Trigger
  | wake
  | close
  | report (v : Post)
  deriving DecidableEq, Fintype

namespace Trigger
open Pace

/-- The early impulse spills to column 7, the late one to −7. -/
def front : Trigger → Bool
  | .wake => true
  | .close => false
  | .report v => decide (0 < (v:ℤ))

/-- The source event must pass the pin selection when there is one. -/
def takes : Trigger → Call → Prop
  | .wake, .begin | .close, .closing => True
  | .report v, .event p => (v:ℤ) ∈ p.pins
  | _, _ => False

/-- The frame from which the impulse is counted, relative to the call. -/
def anchor : Trigger → ℤ
  | .wake => 0
  | .close => -H
  | .report v => place v

/-- The second train always has the opposite sign. -/
def column (r : Trigger) (second : Bool) : ℤ :=
  if r.front then (if second then 1 else 0) else (if second then -7 else -6)

/-- Use the slow tap for late impulses. -/
def delay (r : Trigger) : ℤ := if r.front then 0 else late

/-- The physical tap contributes this many whole frames of delay
after accounting for the column shift. -/
def phase (r : Trigger) (second : Bool) := r.delay - r.column second * J

/-- How far in advance of the external call the bit is needed. -/
def credit (r : Trigger) (second : Bool) := r.phase second - r.anchor

variable {g : Scale} {target : ℕ} {p : Plan g target} {r : Trigger}
  {t z : ℤ} {a : Packet} {s : Call} {b : Bool}

theorem near (r : Trigger) (b : Bool) : Near (r.credit b) := by
  have size := order
  have bounds : -7 ≤ r.column b ∧ r.column b ≤ 1 := by
    rw [column]
    split <;> split <;> decide
  have rate : 0 ≤ r.delay ∧ r.delay ≤ H := by rw [delay]; split <;> omega
  have low := scale bounds.1
  have high := scale bounds.2
  rw [Near,clipped,credit,phase]
  cases r with
  | wake | close => rw [anchor]; omega
  | report v =>
    rw [anchor,place]
    have pos : -14 ≤ (v:ℤ) ∧ (v:ℤ) ≤ 33 := by rcases v.bounds with l|u <;> omega
    have left := scale pos.1
    have right := scale pos.2
    omega

private theorem report_ready (v : Post) (w : Pace.Window a t z) (take : (v:ℤ) ∈ a.pins) :
    Active z (t-(report v).credit b) := by
  have room := order
  have reserve : late+8*J+(Plan.lead:ℤ) < 20*H := by decide
  have cap : (Plan.lead:ℤ) + headroom ≤ H + late + 9*J := by decide
  have gap : H ≤ 2*J := by decide
  have h := margins
  obtain ⟨first,last,cutoff,long⟩ := w
  have nonneg : 0 ≤ t := by rcases first with ⟨_,eq⟩ | ⟨_,lo⟩ <;> omega
  rw [Active,credit,phase,anchor,place,delay,column,front]
  rcases pin_bounds take with ⟨up,lo,hi⟩|⟨down,lo,hi⟩
  · have earlyAt := cutoff.mp up
    have left := scale lo
    have right := scale hi
    rw [if_pos (decide_eq_true (by omega)),if_pos (decide_eq_true (by omega))]
    cases b <;> simp only [if_false,if_true,Bool.false_eq_true] <;> omega
  · have lateAt := mt cutoff.mpr (Bool.eq_false_iff.mp down)
    have left := scale lo
    have right := scale hi
    rw [if_neg (by simp; omega),if_neg (by simp; omega)]
    cases b <;> simp only [if_false,if_true,Bool.false_eq_true] <;> omega

theorem routed (high : 180*beat ≤ target) (take : r.takes s) (b : Bool) :
    Plan.Routed g target s (r.credit b) := by
  refine ⟨near r b,?_⟩
  intro p t h
  have long : 180*H ≤ p.extent := by
    have ht := h.long high
    unfold Plan.Long at ht
    unfold H
    omega
  cases r <;> cases s <;> simp only [takes] at take
  case report.event v pkt => exact report_ready v (window high h) take
  case wake.begin =>
    obtain ⟨_,rfl⟩ := h
    have pos := order
    have cap : J+Plan.lead < 180*H := by decide
    cases b <;> simp [credit,phase,delay,column,front,anchor] <;> omega
  case close.closing =>
    obtain ⟨_,rfl⟩ := h
    have pos := order
    have cap : (Plan.lead:ℤ) ≤ H+late+6*J := by decide
    cases b <;> simp [credit,phase,delay,column,front,anchor] <;> omega

/-- There is some source call requiring this impulse at frame t. -/
def On (p : Plan g target) (r : Trigger) (t : ℤ) :=
  ∃ s, r.takes s ∧ p.On s (t-r.anchor)

/-- Union the packet cases before allocating wires to an impulse. -/
def driver (r : Trigger) (b : Bool) : Driver g target :=
  {e | ∃ s, r.takes s ∧ e ∈ Plan.feed s (r.credit b)}

theorem correct (high : 180*beat ≤ target) :
    p.Sends (r.driver b) t ↔ On p r (t+r.phase b) := by
  constructor
  · rintro ⟨i,rfl,e,h,s,take,mem⟩
    refine ⟨s,take,?_⟩
    rw [add_sub_assoc]
    exact ((routed high take b).correct high).mp ⟨i,rfl,e,h,mem⟩
  · rintro ⟨s,take,goal⟩
    rw [add_sub_assoc] at goal
    obtain ⟨i,eq,e,h,mem⟩ := ((routed high take b).correct high).mpr goal
    exact ⟨i,eq,e,h,s,take,mem⟩

end Trigger

end Planar.Relay
