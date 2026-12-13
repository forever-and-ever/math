import Planar.Faces

/-! # The blade and the two boundary streams -/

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

/-- Denominator and magnitude at a pulse of the register. -/
def echo (g : Scale) (y : Nat) := 1+g.radix^y

theorem echo_low (pos : 0<k) : g.Tone (g.echo k) 1 := by
  simpa only [echo,mul_one] using g.first.plus 1 pos

theorem restored (g : Scale) (pos : 0<k) : g.radix*g.radix^(k-1)=g.radix^k := by
  rw [← pow_succ',Nat.sub_add_cancel pos]

theorem addr_pos (g : Scale) (m : Nat) : 0<g.addr m := by have := g.deep m; omega

/-- Unique physical destination after a negative pulse. -/
def target (g : Scale) (n : Nat) : Goal (Vertex g) :=
  ⟨.inl .stop,g.radix^(g.addr n-1),g.echo (g.addr n),(echo_low (g.addr_pos n)).one⟩

/-- Color for states reached without writing a digit. -/
def reset : Color := (0,false)

/-- One reflected shear. It drains the blank after the gate. -/
abbrev valve (g : Scale) : Tap (Vertex g) :=
  ⟨.inl .blade,g.face (.read .after span) reset,1,by decide,-(g.radix^(beat+2))⟩

/-- Three affine controls and one blade. -/
abbrev motor (g : Scale) : Machine (Vertex g) :=
  ⟨g.engine,[g.valve]⟩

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
