import Planar.Reader

/-! # A divisible remainder with bounded quotient -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

/-- Control of both places survives deflation by a known power. -/
def Tail (g : Scale) (i : Nat) (x cap : R) := ∃ y, x=g.radix^i*y ∧ |y|≤cap

variable {g : Scale} {i j : Nat} {x y a b c : R}

theorem Tail.power (le : i≤j) : g.Tail i (g.radix^j) 1 :=
  ⟨_,by rw [← pow_add,Nat.add_sub_of_le le],g.power (j-i)⟩

theorem Tail.weaken (t : g.Tail i x a) (le : j ≤ i) : g.Tail j x a := by
  obtain ⟨u,rfl,h⟩ := t
  exact ⟨g.radix^(i-j)*u,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le],
    cap_mul (g.power _) h (by rw [one_mul])⟩

theorem Tail.mul (t : g.Tail i x a) (h : |y|≤b) (bound : a*b≤c) : g.Tail i (y*x) c := by
  obtain ⟨u,rfl,cap⟩ := t
  exact ⟨u*y,by ring,cap_mul cap h bound⟩

theorem Tail.add (t : g.Tail i x a) (s : g.Tail i y b) (bound : a+b≤c) : g.Tail i (x+y) c := by
  obtain ⟨u,rfl,hu⟩ := t
  obtain ⟨v,rfl,hv⟩ := s
  exact ⟨u+v,by ring,cap_add hu hv bound⟩

theorem Tail.sub (t : g.Tail i x a) (s : g.Tail i y b) (bound : a+b≤c) : g.Tail i (x-y) c := by
  obtain ⟨u,rfl,hu⟩ := t
  obtain ⟨v,rfl,hv⟩ := s
  exact ⟨u-v,by ring,cap_sub hu hv bound⟩

theorem Tail.cancel (t : g.Tail i (g.echo beat*x) a) (bound : 2*a≤b) : g.Tail i x b := by
  obtain ⟨u,id,h⟩ := t
  have e := echo_low (g := g) (by have := beat_pos; omega : 0<beat)
  refine ⟨ratio u e.one,?_,cap_ratio h e.room.large bound⟩
  refine mul_right_cancel₀ g.echo_ne ?_
  rw [mul_assoc,restore,← id,mul_comm]

theorem Tail.den (pos : 0 < i) (t : g.Tail i (x-1) a) (bound : a≤10000) : g.Tone x 1 := by
  obtain ⟨u,eq,h⟩ := t
  rw [show x=(↑(1:Int):R)+g.radix^i*u by rw [Int.cast_one,← eq]; ring]
  exact Tone.from_tail pos (h.trans bound)

/-- A small perturbation of one signed unit. -/
def Speck (g : Scale) (x : R) := ∃ d : Int, (d=1 ∨ d= -1) ∧ g.Tail 1 (x-d) 10

theorem Speck.negative (g : Scale) : g.Speck (-1) :=
  ⟨-1,.inr rfl,0,by simp,by norm_num⟩

theorem Speck.neg (h : g.Speck x) : g.Speck (-x) := by
  obtain ⟨d,s,u,eq,b⟩ := h
  refine ⟨-d,by omega,-u,?_,by rwa [abs_neg]⟩
  rw [Int.cast_neg]
  linear_combination -eq

theorem Speck.light (h : g.Speck x) : |x| ≤ 11 := by
  obtain ⟨d,s,u,eq,b⟩ := h
  have sign : |(d:R)|≤1 := by rcases s with rfl|rfl <;> norm_num
  rw [show x=d+g.radix^1*u by linear_combination eq]
  exact cap_add sign (cap_mul (g.power _) b (show (1:R)*10≤10 by norm_num)) (by norm_num)

end
end Planar.Shuttle.Scale
