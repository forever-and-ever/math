import Planar.Numbering

/-!
# The address gap authenticates arithmetic calls

After cancellation of the logical stride, every arithmetic call has to
land below the smallest key. Such an address is necessarily an input in
slot zero. Solving backwards for its preimage gives exactly one key in
the last slot. No matrix for dispatch is needed.
-/

namespace Planar.Street
open Mortality OneCounter Compiler FixedForward Sieve
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- The address equation once the logical counter terms cancel. -/
def Job.align (o : Job) (i j : Nat) : Prop :=
  match o with
  | .cut r => r.den*j + r.num*(3200*width + o.origin) = r.den*12 + r.num*i
  | .add _ => j + (3200*width + o.origin) = 12+i

variable {o : Job} {n m x y l j c d : Nat}

private theorem separate (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (act : o.applies n m) :
    o.effect x y ∧ o.align (width*l+c) (width*j+d) := by
  have := p.slot
  have := p.hi
  have := q.slot
  have := q.hi
  norm_num [Code, scale, stride, bias, width] at a b
  cases o with
  | cut r =>
    have update : (Job.cut r).effect x y := by
      cases r <;> norm_num [Job.applies, Job.effect, fee, Job.origin, Ratio.den, Ratio.num,
        scale, stride, bias, width] at act ⊢ <;> omega
    refine ⟨update, ?_⟩
    cases r <;> norm_num [Job.applies, Job.align, Job.effect, fee, Job.origin, Ratio.den,
      Ratio.num, scale, stride, bias, width] at act update ⊢ <;> linarith only [a, b, act, update]
  | add k =>
    cases k <;>
      norm_num [Job.applies, Job.align, Job.effect, rise, Job.origin, scale, stride, width] at act ⊢ <;>
      omega

private theorem below (p : Site x l c) (eq : o.align (width*l+c) (width*j+d)) :
    width*j+d < 240000 := by
  have := p.slot
  have := p.hi
  cases o with
  | cut r =>
    cases r <;> norm_num [Job.align, Ratio.den, Ratio.num, Job.origin, width] at eq ⊢ <;> omega
  | add k =>
    cases k <;> norm_num [Job.align, Job.origin, width] at eq ⊢ <;> omega

private theorem preimage {s : Nat} (p : Site x l c)
    (eq : o.align (width*l+c) (input s)) (hs : s ≤ 278) :
    l=3200 ∧ c=o.key s := by
  have := p.slot
  have := p.hi
  cases o with
  | cut r =>
    cases r <;> norm_num [Job.align, Ratio.den, Ratio.num, Job.origin, Job.key, Job.pitch, input,
      width] at eq ⊢ <;> omega
  | add k =>
    cases k <;> norm_num [Job.align, Job.origin, Job.key, Job.pitch, input, width] at eq ⊢ <;> omega

theorem forced (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (act : o.applies n m) :
    ∃ s ≤ 278, l=3200 ∧ c=o.key s ∧ j=0 ∧ d=input s ∧ o.effect x y := by
  obtain ⟨update, eq⟩ := separate a p b q act
  have small := below p eq
  unfold width at small
  obtain rfl : j=0 := by omega
  rw [Nat.mul_zero, Nat.zero_add] at eq
  rcases q.across rfl with ⟨s, hs, rfl⟩ | ⟨k, t, ht, rfl⟩
  · have key := preimage p eq hs
    exact ⟨s, hs, key.1, key.2, rfl, rfl, update⟩
  · have large := key_bound k ht
    omega

theorem move_cut {r : Ratio} {z : Nat} (h : n=r.den*z)
    (bill : m+program.board.fee r=r.num*z) : (Job.cut r).applies n m := by
  change r.den*(m+fee r)=r.num*n
  rw [show m+fee r=r.num*z from bill, h]
  ring

theorem settle {s : Nat} (a : Code n x 3200 (o.key s)) (b : Code m y 0 (input s))
    (p : Site y 0 (input s)) (update : o.effect x y) : program.Step n m := by
  have room := b.size p
  refine ⟨?_, ⟨y, 0, input s, b, p⟩⟩
  cases o with
  | add k =>
    have result : m=n+rise k := by
      cases k <;> norm_num [Code, Job.key, Job.origin, Job.pitch, Job.effect, rise,
        input, width, scale, stride, bias] at a b update ⊢ <;> omega
    rw [result]
    exact .grow k
  | cut r =>
    have exactCost : r.den*(m+fee r)=r.num*n := by
      cases r <;> norm_num [Code, Job.key, Job.origin, Job.pitch, Job.effect, Ratio.den, Ratio.num,
        fee, input, width, scale, stride, bias] at a b update ⊢ <;> omega
    refine .contract r (d := n/r.den) ?_ ?_ (by omega) ?_ ?_
    · cases r <;> simp only [Ratio.den, Ratio.num] at exactCost ⊢ <;> omega
    · cases r <;> simp only [Ratio.den, Ratio.num, Ratio.wait] at exactCost ⊢ <;> omega
    · cases r <;> simp only [Ratio.den, Ratio.num] at exactCost ⊢ <;> omega
    · change m+fee r=_
      cases r <;> simp only [Ratio.den, Ratio.num] at exactCost ⊢ <;> omega

end Planar.Street
