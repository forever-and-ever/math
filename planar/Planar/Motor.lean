import Planar.Faces

/-! # The three operations and the two boundary streams -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section
variable {g : Scale} {a b d v : Int} {k : Nat}

/-- Logical radix of this instance. -/
abbrev radix (g : Scale) := g.engine.Z

theorem radix_dvd (g : Scale) : P ∣ g.radix :=
  dvd_pow_self (n := g.engine.size) P (by have := g.engine.bounds.2.2.2; omega)

theorem radix_big (g : Scale) : 1 < g.radix :=
  one_lt_pow₀ (n := g.engine.size) (by decide : 1 < P) (by have := g.engine.bounds.2.2.2; omega)

theorem radix_ne (g : Scale) : g.radix≠0 := (lt_trans (by decide : (0:Int)<1) g.radix_big).ne'

/-- A specified digit in the logical radix. -/
def Tone (g : Scale) (a d : Int) := g.radix ∣ a-d

theorem Tone.unit (h : g.Tone a d) (unit : ¬P ∣ d) : ¬P ∣ a :=
  fun hit => unit ((dvd_sub_right hit).mp (g.radix_dvd.trans h))

theorem Tone.one (h : g.Tone b 1) : ¬P ∣ b := h.unit (by decide)

theorem Tone.relative (h : g.Tone v d) (ok : g.Tone b 1) : ∃ r, v=d*b+g.radix*r := by
  have div : g.radix ∣ v-d*b := by
    rw [show v-d*b=v-d-d*(b-1) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right ok d)
  obtain ⟨r,eq⟩ := div
  exact ⟨r,by omega⟩

theorem Tone.plus (h : g.Tone a d) (x : Int) (pos : 0<k) :
    g.Tone (a+g.radix^k*x) d := by
  unfold Tone
  rw [add_sub_right_comm]
  exact dvd_add h (dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') x)

theorem first (g : Scale) : g.Tone 1 1 := by simp [Tone]

/-- Denominator encoding a length and its delayed copy. -/
def backing (g : Scale) (n : Nat) := 1+g.radix^(n+g.shift)

theorem constant (g : Scale) (n : Nat) : g.Tone (g.backing n) 1 := by
  have pos := g.delay_high
  simpa only [backing,mul_one] using g.first.plus (k := n+g.shift) 1 (by omega)

/-- Unique physical destination after the negative pulse. -/
def target (g : Scale) (n : Nat) : Goal (Vertex g) :=
  ⟨.inl .stop,g.radix^(n+g.shift-1),g.backing n,(g.constant n).one⟩

/-- Color for states reached without writing a digit. -/
def reset : Color := (0,false)

/-- Additional blanks skipped at a gate. -/
def skip (g : Scale) : Gate → Nat
  | .split | .stop => 1
  | .pay => g.charge-1
  | .rise => g.shift-stepSize-1

theorem skip_pos (g : Scale) (j : Gate) : 0 < g.skip j := by
  have := g.fee_high
  have := g.delay_high
  cases j <;> simp only [skip] <;> omega

/-- The new clock starts partway through the compulsory blank run. -/
def land : Gate → Place
  | .split => .read (.cycle .split) 3
  | .pay => .read (.entry true) 0
  | .rise | .stop => .read (.entry false) 0

/-- After draining, subtract the original numerator and, at the two
length-changing gates, add the new delayed copy. -/
def weight (g : Scale) (j : Gate) :=
  if j=.split then -(g.radix^2) else g.radix^(g.shift-1)-g.radix^(g.skip j)

/-- Gate data; no tap for stop is included among the matrices. -/
abbrev valve (g : Scale) (j : Gate) : Tap (Vertex g) :=
  ⟨.inl j,g.face (land j) reset,g.skip j,g.skip_pos j,g.weight j⟩

/-- Three affine controls, a split, a paid exit, and a translation. -/
abbrev motor (g : Scale) : Machine (Vertex g) :=
  ⟨g.engine,[g.valve .split,g.valve .pay,g.valve .rise]⟩

theorem listed {j : Gate} (ne : j ≠ .stop) : g.valve j ∈ g.motor.ports := by
  cases j <;> first | contradiction | simp

theorem named {p : Tap (Vertex g)} (h : p ∈ g.motor.ports) :
    ∃ j, j≠.stop ∧ p=g.valve j := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e
  · exact ⟨.split,by decide,e⟩
  · exact ⟨.pay,by decide,e⟩
  · exact ⟨.rise,by decide,e⟩

/-- The gain starts within one block, so a nonzero pulse cannot be
hidden in any whole block deleted by a port. -/
theorem clearance {l : Nat} (unit : ¬P ∣ v) (fit : g.radix^l ∣ g.engine.gain*(g.radix^k*v)) :
    l≤k := by
  by_contra! bad
  have div := (pow_dvd_pow g.radix bad).trans fit
  rw [pow_succ,mul_left_comm g.engine.gain] at div
  have block := (mul_dvd_mul_iff_left (pow_ne_zero _ g.radix_ne)).mp div
  have one := (pow_dvd_pow P g.engine.bounds.2.2.2).trans block
  rw [Graph.gain,pow_succ,mul_assoc] at one
  have out := (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide : P≠0))).mp one
  exact mul_unit g.engine.unscaled unit out

end
end Planar.Shuttle.Scale
