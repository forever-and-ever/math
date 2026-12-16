import Planar.RelayCarry
import Planar.RelayShade

/-!
# Tick costs range over a finite alphabet

Cut a paid word at exact tick boundaries. A nonterminal payment
has a full tick of ordinary strokes. A final payment has one fewer
ordinary stroke, since its last place is the gate.
-/

namespace Planar.Relay.Fare
open MatrixMortality ReturnHinge

instance finiteStrokes : Finite ReturnHinge.Stroke :=
  Finite.of_surjective (fun b : Option Bool => match b with
    | none => ReturnHinge.Stroke.fire
    | some false => .dark
    | some true => .bright) (by
    rintro (_|_|_)
    · exact ⟨some false,rfl⟩
    · exact ⟨some true,rfl⟩
    · exact ⟨none,rfl⟩)

/-- Physical coordinate at an exact tick, with unknown future data. -/
def port (m : Rig) (a : ℚ) : Beam := ⟨a,-m.dial.gain⟩

/-- Positions per tick. -/
def width (m : Rig) := 2*m.plate.frame

/-- Price of an ordinary tick, excluding the state at the next tick. -/
def fee (m : Rig) (l : List ReturnHinge.Stroke) (d : ℤ) :=
  (pull m l (Beam.fixed 0)).bias+m.dial.gain*(m.Z*d)

/-- Price of a tick ending at a gate. -/
def last (m : Rig) (l : List ReturnHinge.Stroke) (d : ℤ) (later : Bool) :=
  ReturnHinge.Stroke.charge m.dial l (input m.dial m.dial.device.delta) +
    m.dial.gain*(m.Z*(d+forecast m.clock later))

/-- Three pulse digits and all ordinary words of the right length. -/
def fees (m : Rig) := {v | ∃ l : List ReturnHinge.Stroke, l.length = width m ∧
    ∃ d : ℤ, (d = 0 ∨ d = 1 ∨ d = -1) ∧ v = fee m l d}

/-- The possible final prices; the forecast is just one bit. -/
def ends (m : Rig) := {v | ∃ l : List ReturnHinge.Stroke, l.length+1 = width m ∧
    ∃ d : ℤ, (d = 0 ∨ d = 1 ∨ d = -1) ∧ ∃ b, v = last m l d b}

/-- Possible intermediate prices on a paid path, plus the initial
price even when there is no such path. -/
def reserve (m : Rig) :=
  insert m.dial.base (Lattice.cuts m.Z m.dial.base (fees m) (ends m))

private theorem digits : {d : ℤ | d = 0 ∨ d = 1 ∨ d = -1}.Finite :=
  (Set.finite_Icc (-1:ℤ) 1).subset fun _ h => by
    rw [Set.mem_setOf_eq] at h
    rw [Set.mem_Icc]
    omega

private theorem blocks (n : ℕ) : {l : List ReturnHinge.Stroke | l.length = n}.Finite := by
  have all := Set.finite_range (fun w : List.Vector ReturnHinge.Stroke n => w.val)
  exact all.subset fun l h => ⟨⟨l,h⟩,rfl⟩

theorem reserve_finite (m : Rig) : (reserve m).Finite := by
  have costs : (fees m).Finite := by
    refine ((blocks (width m)).image2 (fee m) digits).subset ?_
    rintro v ⟨l,hl,d,hd,rfl⟩
    exact ⟨l,hl,d,hd,rfl⟩
  have final : (ends m).Finite := by
    have combos := digits.prod (Set.finite_univ (α := Bool))
    refine ((blocks (width m-1)).image2 (fun l p => last m l p.1 p.2) combos).subset ?_
    rintro v ⟨l,hl,d,hd,b,rfl⟩
    exact ⟨l,show l.length = width m-1 by omega,(d,b),⟨hd,trivial⟩,rfl⟩
  exact (Lattice.finite _ (m.tick.rapid.trans (by norm_num)) costs final).insert _

variable {m : Rig} {x y : Beam} {a b : ℚ} {l : List ReturnHinge.Stroke} {d : ℤ}

theorem port_eval (m : Rig) (a u : ℚ) :
    (port m a).eval u = a-m.dial.gain*u := by
  simp [port,Beam.eval,sub_eq_add_neg]

theorem spread (l : List ReturnHinge.Stroke) (m : Rig) (x : Beam) (u : ℚ) :
    (pull m l x).eval u = (pull m l (Beam.fixed 0)).bias+m.r^l.length*x.eval u := by
  induction l with
  | nil => simp [pull,Beam.fixed]
  | cons i l ih =>
    rw [pull,pull,List.length_cons,pow_succ']
    unfold Beam.eval at ih ⊢
    linear_combination m.r*ih

theorem turn (len : l.length = width m) (eq : a = fee m l d + m.Z*b) :
    owe m d (port m a) = pull m l (port m b) := by
  refine Beam.ext_eval fun u => ?_
  rw [owe_eval,spread,port_eval,port_eval,len,eq,fee,
    show m.r^width m = m.Z from m.tick.period.symm]
  ring

end Planar.Relay.Fare
