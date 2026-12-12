import Planar.Unwind

/-!
# Writing a label

Each bit costs one clock tick. Even before a label is complete, the
first bit must be one. At the penultimate bit the whole proposed
transition, including any counter test, becomes visible.
-/

namespace Planar.Drum
open Mortality Sieve OneCounter

/-- State of the logical arithmetic graph. -/
structure Point where
  /-- Position within the nineteen-beat instruction. -/
  phase : Nat
  /-- Register, read modulo the 33-digit width. -/
  word : Nat
  /-- Positive integer storing the two counters and the clock. -/
  count : Nat

/-- Edges are filtered at their destination. -/
def Step (p q : Point) :=
  (∃ r, Stroke r p.phase p.word p.count q.phase q.word q.count) ∧ Live q.phase q.word q.count

/-- Word of inverse arithmetic operations. -/
abbrev Travel := Reaches Step

variable {b i m s t u v x y w z c : Nat}

theorem putBit (lo : 1 ≤ i) (hi : i≤18) (bit : b≤1)
    (endAt : Live (beat (i+1)%modulus) (5*u+b) (5*y)) :
    Travel ⟨beat i,u,y⟩ ⟨beat (i+1)%modulus,5*u+b,5*y⟩ := by
  have first : Step ⟨beat i,u,y⟩ ⟨(2+b)*beat i,(2+b)*u,(2+b)*y⟩ := by
    refine ⟨?_,between lo hi bit _ _⟩
    have top := beat_lt hi
    rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
    · refine ⟨.half,⟨Nat.mod_eq_of_lt (by omega : 2*beat i<modulus),?_,?_⟩⟩
      · change 2*u+0 ≡ 1*(2*u) [MOD width]; rw [one_mul,add_zero]
      · exact (one_mul _).symm
    · refine ⟨.third,⟨Nat.mod_eq_of_lt top,?_,?_⟩⟩
      · change 3*u+0 ≡ 1*(3*u) [MOD width]; rw [one_mul,add_zero]
      · exact (one_mul _).symm
  refine .tail (Reaches.single first) ⟨?_,endAt⟩
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · refine ⟨.two,closeBeat i (.inl rfl),?_,Nat.mul_left_comm _ _ _⟩
    change 5*(2*u)+0 ≡ 2*(5*u+0) [MOD width]
    rw [Nat.add_zero,Nat.add_zero,Nat.mul_left_comm]
  · refine ⟨.three,closeBeat i (.inr rfl),?_,Nat.mul_left_comm _ _ _⟩
    change 5*(3*u)+3 ≡ 3*(5*u+1) [MOD width]
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

private theorem post (lo : 2 ≤ i) (hi : i≤18) (two : i=2 → Second u)
    (atGate : i=18 → Live (beat 18) u y) : Live (beat i) u y := by
  by_cases last : i=18
  · subst i; exact atGate rfl
  obtain ⟨a,b,c,d⟩ := phase_marks (by omega) hi
  exact ⟨0,⟨(beat_mem hi).1,fun h => (a h).elim,fun h => by have := b h; omega,
    fun h => two (c h),fun h => (last (d h)).elim,fun _ => rfl⟩,.inl rfl⟩

theorem Script.route (script : Script i m) (cap : i≤17) (bit : u%5≤1)
    (check : i=17 → Live (beat 18) (5^i*u+m) (5^i*y)) :
    Travel ⟨beat 1,u,y⟩ ⟨beat (i+1),5^i*u+m,5^i*y⟩ := by
  induction script with
  | first =>
    have ok : Live (beat 2) (5*u+1) (5*y) := by
      refine post le_rfl (by decide) (fun _ => ?_) (by omega)
      unfold Second
      omega
    exact putBit (by decide) (by decide) (b := 1) le_rfl ok
  | @next i m b prev next ih =>
    have pos := prev.length.1
    have room := beat_lt (i := i+1+1) (by omega)
    have good := ih (by omega) (by omega)
    have ok : Live (beat (i+1+1)) (5^(i+1)*u+(5*m+b)) (5^(i+1)*y) := by
      refine post (by omega) (by omega) (by omega) ?_
      exact fun h => check (by omega)
    rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,
      ← Nat.mod_eq_of_lt (by omega : beat (i+1+1)<modulus)] at ok ⊢
    exact good.trans (putBit (by omega) (by omega) next ok)

end Planar.Drum
