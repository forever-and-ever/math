import Planar.Faces

/-! # The two-place register -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

variable {g : Scale} {a b v s t : R} {d : Int} {k : Nat}

/-- Logical radix of this instance. -/
abbrev radix (g : Scale) := g.engine.Z

theorem radix_dvd (g : Scale) : pole ∣ g.radix := g.engine.Z_low

theorem positive (g : Scale) : 0<g.radix := g.engine.Z_pos

theorem radix_ne (g : Scale) : g.radix≠0 := g.positive.ne'

theorem tiny (g : Scale) : 1000000000*g.radix ≤ 1 := faint g.engine.size_pos

theorem light (g : Scale) : g.radix<1 := by linarith only [g.tiny]

theorem power (g : Scale) (k : Nat) : |g.radix^k|≤1 := by
  rw [abs_of_pos (pow_pos g.positive _)]
  exact pow_le_one₀ g.positive.le g.light.le

theorem short (g : Scale) (pos : 0<k) : g.radix^k≤g.radix :=
  pow_le_of_le_one g.positive.le g.light.le pos.ne'

theorem restored (g : Scale) (pos : 0<k) : g.radix*g.radix^(k-1)=g.radix^k := by
  rw [← pow_succ',Nat.sub_add_cancel pos]

theorem addr_pos (g : Scale) (m : Nat) : 0<g.addr m := by have := g.deep m; omega

/-- A digit specified simultaneously by divisibility and a real error bound. -/
structure Tone (g : Scale) (a : R) (d : Int) (s : R := 10000) : Prop where
  div : g.radix ∣ a-d
  size : |a-d| ≤ s*g.radix

theorem Tone.unit (h : g.Tone a d s) (u : ¬pole ∣ (d:R)) : IsUnit a :=
  unit_of fun hit => u ((dvd_sub_right hit).mp (g.radix_dvd.trans h.div))

theorem Tone.one (h : g.Tone b 1 s) : IsUnit b := h.unit (by rw [Int.cast_one]; exact pole_one)

theorem Tone.relative (h : g.Tone v d s) (ok : g.Tone b 1 t) :
    ∃ r, v=d*b+g.radix*r := by
  have low := ok.div
  rw [Int.cast_one] at low
  have div : g.radix ∣ v-d*b := by
    rw [show v-d*b=v-d-d*(b-1) by ring]
    exact dvd_sub h.div (dvd_mul_of_dvd_right low d)
  obtain ⟨r,eq⟩ := div
  exact ⟨r,by linear_combination eq⟩

theorem Tone.relax (h : g.Tone v d s) (le : s≤t) : g.Tone v d t :=
  ⟨h.div,h.size.trans (mul_le_mul_of_nonneg_right le g.positive.le)⟩

theorem Tone.from_tail (pos : 0<k) (h : |v|≤s) :
    g.Tone (d+g.radix^k*v) d s := by
  constructor
  · rw [add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _
  · rw [add_sub_cancel_left,abs_mul,abs_of_pos (pow_pos g.positive k),mul_comm]
    exact mul_le_mul h (g.short pos) (pow_pos g.positive k).le ((abs_nonneg _).trans h)

theorem first (g : Scale) : g.Tone 1 1 := by
  constructor
  · simp
  · rw [Int.cast_one,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) g.positive.le

theorem Tone.room (den : g.Tone b 1) : g.Tone b 1 20000 := den.relax (by norm_num)

theorem Tone.large (den : g.Tone b 1 20000) : 1≤2*|b| := by
  have near := (abs_le.mp den.size).1
  rw [Int.cast_one] at near
  linarith only [near,g.tiny,le_abs_self b]

/-- Denominator at an ordinary pulse of the register. -/
def echo (g : Scale) (y : Nat) := 1+g.radix^y

theorem echo_low (pos : 0<k) : g.Tone (g.echo k) 1 := by
  simpa only [echo,mul_one,Int.cast_one] using
    (Tone.from_tail (g := g) (d := 1) pos (cap_one.trans (by norm_num : (1:R)≤10000)))

theorem echo_ne (g : Scale) : g.echo beat≠0 :=
  (echo_low (g := g) (k := beat) (by have := beat_pos; omega)).one.ne_zero

end
end Planar.Shuttle.Scale
