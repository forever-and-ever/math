import Planar.RelayDocket

/-!
# Local payments in the reverse direction

A docket can contain several physical points because a controller may
already have guessed the next several labels. To pay for a transition
we pull every point of the selected successor docket back to some point
in the current docket. The payment itself is an ordinary finite word.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Fare
open ReturnHinge.Stroke

/-- Prepend ordinary strokes without inserting an intermediate marker. -/
def pull (m : Rig) : List ReturnHinge.Stroke → Beam → Beam
  | [], y => y
  | a::l, y =>
    let x := pull m l y
    ⟨a.bit+m.r*(x.bias-a.fee*m.dial.mask),m.r*x.rate⟩

/-- Prepend one tick with a prescribed digit. -/
def owe (m : Rig) (d : ℤ) (x : Beam) := x.apply ⟨m.Z*d,m.Z⟩

/-- A one-tick payment. The two insets need not be equal. -/
def Link (m : Rig) (a : Docket) (d : ℤ) (b : Docket) :=
  ∀ y ∈ b.ports, ∃ x ∈ a.ports, ∃ l : List ReturnHinge.Stroke,
    l.length+b.inset = 2*m.plate.frame+a.inset ∧ owe m d x = pull m l y

/-- All strokes up to and including the gate can be paid. -/
def Paid (m : Rig) (a : Docket) (k : ℕ) (v : ℚ) :=
  ∃ x ∈ a.ports, ∃ l : List ReturnHinge.Stroke,
    l.length+1 = 2*m.plate.frame*k+a.inset ∧
    x.eval v = charge m.dial l (input m.dial m.dial.device.delta)

variable {m : Rig} {a b : Docket} {k : ℕ} {v : ℚ} {d : ℤ}

theorem pull_eval {y : Beam} {t : List ReturnHinge.Stroke} {z : ℚ}
    (tail : y.eval v = charge m.dial t z) (l : List ReturnHinge.Stroke) :
    (pull m l y).eval v = charge m.dial (l++t) z := by
  induction l with
  | nil => exact tail
  | cons i l ih =>
    rw [List.cons_append,charge_cons,← ih,pull]
    simp only [Beam.eval,Rig.r]
    ring

theorem owe_eval (m : Rig) (d : ℤ) (x : Beam) (v : ℚ) :
    (owe m d x).eval v = x.eval (m.Z*(d+v)) := by
  rw [owe,Beam.apply_eval]
  congr 1
  rw [Beam.eval,mul_add]

theorem Link.extend (edge : Link m a d b) (tail : Paid m b k v) :
    Paid m a (k+1) (m.Z*(d+v)) := by
  obtain ⟨y,mem,t,size,eq⟩ := tail
  obtain ⟨x,port,l,cost,pay⟩ := edge y mem
  refine ⟨x,port,l++t,?_,?_⟩
  · rw [List.length_append,Nat.mul_succ]
    omega
  · rw [← owe_eval,pay]
    exact pull_eval eq l

theorem Link.blank (edge : Link m a 0 b) (tail : Paid m b k v) :
    Paid m a (k+1) (m.Z*v) := by
  simpa only [Int.cast_zero,zero_add] using edge.extend tail

theorem Paid.balance (h : Paid m (root m) k v) :
    Balance m.dial (2*m.plate.frame*k) v := by
  obtain ⟨x,port,l,size,eq⟩ := h
  have same : x = Beam.source m := List.mem_singleton.mp port
  have len : l.length+1 = 2*m.plate.frame*k := size
  rw [same,Beam.source_eval,ReturnHinge.Stroke.charge,len] at eq
  exact ⟨l,len,by rw [eq,sub_add_cancel]⟩

end Fare

/-- The reverse checks. Only the launch and the odd-frame finish
require a whole word. Ordinary phrases are checked a tick at a time. -/
structure Funding (m : Rig) (g : Scale) (target : ℕ) (table : List Docket) : Prop where
  opening : root m ∈ table
  launch : ∃ k, Balance m.dial (2*m.plate.frame*k) (1+m.dial.edge+m.Z^(k+seed g))
  finish : let t := 2*m.plate.frame*target + m.plate.frame
    Balance m.dial t (-m.Z^target-m.r^t*(1-m.dial.edge))
  wait : ∀ a ∈ table, ∃ b ∈ table,
    Serves g target b a.cursor (a.elapsed+1) ∧ Fare.Link m a 0 b
  move : ∀ a ∈ table, ∀ d t, Strike g a.cursor (a.elapsed+1) d t →
    t ≠ .band .reflection → ∃ b ∈ table, Serves g target b t 0 ∧ Fare.Link m a d b
  endAt : ∀ a ∈ table, ∀ e later, Order g target a.cursor (a.elapsed+1) e later →
    Fare.Paid m a 1 (m.Z*(e+forecast m.clock later))

end Planar.Relay
