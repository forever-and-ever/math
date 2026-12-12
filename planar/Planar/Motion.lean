import Planar.Tariff

/-!
# The two moves

The axis at column zero permits any number of vertical moves. Leaving
it fixes the slot modulo the first lock. Each further rightward move
adds one prime to the known divisors of the slot, while a vertical
move would break the current lock.
-/

namespace Planar.Street
open Mortality OneCounter Sieve Locks

/-- A run of the reversed counter program. -/
abbrev Run (x q : Nat) :=
  Reaches (OneCounter.Step fixedProgram) zeroHaltConfiguration ⟨q,x⟩

theorem reset (x : Nat) : Run x 278 := by
  induction x with
  | zero => exact .refl _
  | succ x ih => exact .tail ih (cleanup x)

/-- How much of an absolute slot is known on a calibration prefix. -/
structure Locked (w c : Nat) : Prop where
  small : c<ramp
  anchored : 0<c → anchor ∣ w
  passed : ∀ i, 0 < i → i≤c → pin i ∣ w

theorem Locked.axis (w : Nat) : Locked w 0 :=
  ⟨by decide,fun h => False.elim (by omega),fun _ h k => False.elim (by omega)⟩

namespace Gauge

/-- The invariant of a decoded computation at a normalized length. -/
inductive Cursor (g : Gauge) (n : Nat) : Prop
  | path {w c : Nat} (code : g.Code n w c) (lock : Locked w c)
  | comb {x l c s : Nat} (code : g.Code n (g.level x l) (ramp+c))
      (p : g.site x s l c) (run : Run x s)

variable {g : Gauge} {x w c n m l j s t d v : Nat}

theorem level_pin (g : Gauge) {i : Nat} (lo : 0 < i) (hi : i≤ramp) (x l : Nat) :
    g.level x l ≡ l [MOD pin i] := by
  have hit := (dvd_mul_of_dvd_left (g.vertical i lo hi).1 x).modEq_zero_nat
  simpa [level] using hit.add_right l

private theorem translated (code : g.Code n w c) (bound : c≤ramp+goal+1)
    (ok : g.Legal n) : g.Landing n 1 c 0 w 0 := by
  refine locate ok ?_ (by decide) ?_ (by decide)
  · unfold Impact
    rw [one_mul,one_mul,mul_zero,add_zero,add_zero,code]
  · unfold ramp goal at bound
    unfold limit ramp; omega

private theorem crossRamp (lock : Locked w c) (code : g.Code n v d)
    (step : (v=w+1 ∧ d=c) ∨ (v=w ∧ d=c+1)) (ok : g.Legal n) : g.Cursor n := by
  have room := lock.small
  have bound : d≤ramp := by omega
  cases translated code (by omega) ok with
  | axis align =>
    obtain rfl : d=0 := align
    exact .path code (Locked.axis _)
  | @path i lo hi col slot first =>
    rw [one_mul,add_zero] at col
    subst i
    have hit := Nat.modEq_zero_iff_dvd.mp slot
    have move : v=w ∧ d=c+1 := by
      rcases step with ⟨rfl,rfl⟩|h
      · have div := lock.passed _ lo le_rfl
        have bad : pin d ∣ 1 := (Nat.dvd_add_right div).mp hit
        exact False.elim ((prime d).one_lt.not_ge (Nat.le_of_dvd (by decide) bad))
      · exact h
    obtain ⟨rfl,rfl⟩ := move
    have held : anchor ∣ v := by
      by_cases start : c=0
      · simpa [start,Nat.modEq_zero_iff_dvd] using first
      · exact lock.anchored (by omega)
    have next (i : Nat) (p : 0 < i) (q : i≤c+1) : pin i ∣ v := by
      rcases lt_or_eq_of_le q with lt|rfl
      · exact lock.passed i p (by omega)
      · exact hit
    rcases lt_or_eq_of_le bound with early|endAt
    · exact .path code ⟨early,fun _ => held,next⟩
    · have aligned := g.complete v held (fun i p q => next i p (by omega))
      obtain ⟨x,rfl⟩ := aligned
      rw [endAt] at code
      exact .comb (l := 0) (c := input 278) code
        (.inputLine le_rfl (by decide) (fun _ => rfl)) (reset x)
  | @comb y s l u pos road col slot _ =>
    rw [one_mul,add_zero] at col
    have next : v=w ∧ d=c+1 ∧ u=0 := by omega
    have idx := index_bound (bounds road).1 (bounds road).2
    have before := lock.passed _ idx.1 (by omega)
    rw [next.1,one_mul,add_zero] at slot
    have low := (before.modEq_zero_nat.symm.trans slot).eq_of_lt_of_lt
      (prime _).pos ((bounds road).1.trans_lt (lt_trans (by decide) (pin_bound _)))
    omega

/-- Geometric separation of the input columns, rows and teeth. -/
private theorem position (h : g.site x s l c) :
    s≤278 ∧ ((c=input s ∧ l≤row s 29) ∨
      (∃ u<30, l=row s u ∧ input s≤c ∧ c<goal ∧ (c+1=goal → Tests x s 1)) ∨
      (l=row s (g.clock x)+1 ∧ 32000000≤c ∧ c≤225000000 ∧ 10800 ∣ c+1) ∨
      (c=goal ∧ s=1)) := by
  cases h with
  | inputLine small top => exact ⟨small,.inl ⟨rfl,top⟩⟩
  | @bar _ _ u small id lo hi finish =>
    exact ⟨small,.inr (.inl ⟨u,id,rfl,lo,hi,fun e => (finish e).2⟩)⟩
  | tooth small gate => exact ⟨small,.inr (.inr (.inl ⟨rfl,gate.bound⟩))⟩
  | answer => exact ⟨by decide,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩

private theorem sameStreet (a : g.site x s l c) (b : g.site x t j d)
    (step : (j=l+1 ∧ d=c) ∨ (j=l ∧ d=c+1)) : Tests x s t := by
  obtain ⟨hs,left⟩ := position a
  obtain ⟨ht,right⟩ := position b
  have clock := g.clock_lt x
  by_cases same : s=t
  · rw [same]; exact .refl _
  unfold input row goal at left right
  rcases left with line | ⟨u,ran,slot,lo,hi,finish⟩ | tooth | answer
  · rcases right with h|⟨v,k,h⟩|h|h <;> omega
  · rcases right with h|⟨v,k,h⟩|h|⟨rfl,rfl⟩
    · omega
    · omega
    · omega
    · exact finish (by omega)
  · rcases right with h|⟨v,k,h⟩|h|h <;> omega
  · rcases right with h|⟨v,k,h⟩|h|h <;> omega

private theorem crossComb (p : g.site x s l c) (run : Run x s)
    (code : g.Code m (g.level x j) (ramp+d)) (step : (j=l+1 ∧ d=c) ∨ (j=l ∧ d=c+1))
    (ok : g.Legal m) : g.Cursor m := by
  obtain ⟨lo,hi⟩ := bounds p
  cases translated code (by omega) ok with
  | axis align => unfold ramp at align; omega
  | @path i small bound col slot _ =>
    rw [one_mul,add_zero] at col
    have pos : 0 < j := by omega
    have low := ((g.level_pin small bound x j).symm.trans slot).eq_of_lt_of_lt
      ((by omega : j≤last+1).trans_lt (lt_trans (by decide) (pin_bound _))) (prime _).pos
    omega
  | @comb y t k u pos road col slot auth =>
    rw [one_mul,add_zero] at col slot
    have idx := index_bound (bounds road).1 (bounds road).2
    have matchSlot := ((g.level_pin idx.1 idx.2.le x j).symm.trans slot).eq_of_lt_of_lt
      ((by omega : j≤last+1).trans_lt (lt_trans (by decide) (pin_bound _)))
      ((bounds road).1.trans_lt (lt_trans (by decide) (pin_bound _)))
    obtain rfl : d=u := by omega
    subst k
    have q := auth x code
    exact .comb code q (run.trans (Tests.realize (sameStreet p q step)))

theorem Cursor.up (state : g.Cursor n) (ok : g.Legal (n+g.width)) :
    g.Cursor (n+g.width) := by
  have shift {w c} (code : g.Code n w c) : g.Code (n+g.width) (w+1) c := by
    unfold Code at code ⊢
    rw [Nat.mul_succ]; omega
  cases state with
  | path code lock => exact crossRamp lock (shift code) (.inl ⟨rfl,rfl⟩) ok
  | @comb x l c s code p run => exact crossComb (j := l+1) (d := c) p run (shift code) (.inl ⟨rfl,rfl⟩) ok

theorem Cursor.right (state : g.Cursor n) (eq : n=m+1) (ok : g.Legal m) :
    g.Cursor m := by
  have shift {w c} (code : g.Code n w c) : g.Code m w (c+1) := by
    unfold Code at code ⊢; omega
  cases state with
  | path code lock => exact crossRamp lock (shift code) (.inr ⟨rfl,rfl⟩) ok
  | @comb x l c s code p run => exact crossComb (j := l) (d := c+1) p run (shift code) (.inr ⟨rfl,rfl⟩) ok

end Gauge
end Planar.Street
