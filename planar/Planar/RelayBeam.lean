import Planar.RelayPhrases

/-!
# A single free coefficient for the untested data

At each tick expose the digit at the next tick. What lies beyond that
digit is a single rational parameter. Every step up to a gate is affine
in that parameter, even on a branch which fails a private check. A bound
on two coefficients therefore certifies the whole family of reads.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge

/-- An affine function of the unopened suffix. -/
structure Beam where
  /-- Value with no outstanding data. -/
  bias : ℚ
  /-- Multiplier of the outstanding data. -/
  rate : ℚ
  deriving DecidableEq

namespace Beam

variable (x : Beam)

/-- Evaluate at a specified suffix. -/
def eval (u : ℚ) := x.bias+x.rate*u

/-- The suffix has no effect. -/
def fixed (b : ℚ) : Beam := ⟨b,0⟩

/-- A write, with all its immediate digits already paid. -/
def add (y : ℚ) : Beam := ⟨x.bias+y,x.rate⟩

/-- Apply a physical or arithmetic change of chart. -/
def apply (x y : Beam) : Beam := ⟨x.eval y.bias,x.rate*y.rate⟩

/-- A common prefix of signed digits. -/
def prepend (m : Rig) (ds : List ℤ) (x : Beam) : Beam :=
  ⟨pack m.q ds x.bias,m.r^ds.length*x.rate⟩

/-- Reader coordinate at the start of a segment. -/
def source (m : Rig) : Beam := ⟨m.dial.base,-m.dial.gain⟩

/-- Physical point to the right of a gate, including its write. -/
def sink (m : Rig) (z : Beam) := (source m).apply (z.add m.dial.device.delta)

theorem fixed_eval (b u : ℚ) : (fixed b).eval u = b := by simp [fixed,eval]

theorem add_eval (b u : ℚ) : (x.add b).eval u = x.eval u+b := by
  simp only [eval,add]
  ring

theorem apply_eval (y : Beam) (u : ℚ) : (x.apply y).eval u = x.eval (y.eval u) := by
  simp only [eval,apply]
  ring

theorem prepend_eval (m : Rig) (ds : List ℤ) (u : ℚ) :
    (prepend m ds x).eval u = pack m.q ds (x.eval u) := by
  induction ds with
  | nil => simp [prepend,pack,eval]
  | cons d ds ih =>
    simp only [prepend,eval] at ih
    simp only [prepend,eval,pack,List.length_cons,pow_succ',← ih,Rig.r]
    ring

theorem source_eval (m : Rig) (u : ℚ) : (source m).eval u = input m.dial u := by
  simp [eval,source,input,sub_eq_add_neg]

theorem sink_eval (m : Rig) (z : Beam) (u : ℚ) :
    (sink m z).eval u = m.dial.base-m.dial.gain*(m.dial.device.delta+z.eval u) := by
  rw [sink,apply_eval,source_eval,add_eval,add_comm,input]

/-- Separate absolute bounds and integrality at the very same place. -/
structure Paid (m : Rig) (x : Beam) : Prop where
  constant : Meter m.place m.radius x.bias
  variablePart : Meter m.place (m.radius/1000000) x.rate

/-- Four nonnegative digits beyond a protected region. -/
def SafeBack (m : Rig) (x : Beam) :=
  ∃ (a b c d : ℤ) (y : Beam), 0 ≤ a ∧ a.natAbs ≤ m.radius ∧
    0 ≤ b ∧ b.natAbs ≤ m.radius ∧ 0 ≤ c ∧ c.natAbs ≤ m.radius ∧
    0 ≤ d ∧ d.natAbs ≤ m.radius ∧ Paid m y ∧ x = prepend m [a,b,c,d] y

/-- After a string of ones, only the first of the four digits
must be nonnegative. -/
def EdgeBack (m : Rig) (x : Beam) :=
  ∃ (a b c d : ℤ) (y : Beam), 0 ≤ a ∧ a.natAbs ≤ m.radius ∧ b.natAbs ≤ m.radius ∧
    c.natAbs ≤ m.radius ∧ d.natAbs ≤ m.radius ∧ Safe a [b,c,d] ∧ Paid m y ∧
    x = prepend m [a,b,c,d] y

variable {x} {m : Rig} {u : ℚ}

theorem Paid.rest (p : Paid m x) (bound : Meter m.place 1000000 u) :
    Shelter m.place m.radius 0 (x.eval u) := by
  have cost := p.constant.add (p.variablePart.mul bound)
  exact .rest cost.mem (cost.size.trans (by ring_nf; exact le_rfl))

theorem SafeBack.opened (p : SafeBack m x) (bound : Meter m.place 1000000 u) :
    Shelter m.place m.radius 4 (x.eval u) := by
  obtain ⟨_,_,_,_,_,a,h,b,i,c,j,d,k,charge,rfl⟩ := p
  rw [prepend_eval]
  exact .next a h (.next b i (.next c j (.next d k (charge.rest bound))))

theorem EdgeBack.opened (p : EdgeBack m x) (bound : Meter m.place 1000000 u) :
    ReturnHinge.Fringe m.place m.radius (x.eval u) := by
  obtain ⟨a,b,c,d,y,h,i,j,k,l,safe,charge,rfl⟩ := p
  exact ⟨a,b,c,d,y.eval u,h,i,j,k,l,safe,charge.rest bound,prepend_eval ..⟩

end Beam
end Planar.Relay
