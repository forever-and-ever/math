import MatrixMortality.ReturnResidue
import MatrixMortality.ReturnSamples
import Mathlib.Tactic.NormNum

/-!
# The fourth and fifth returns at finite precision

The fourth return depends on the input. The fifth loses this dependence
at the leading place. Only the inverse trace is expanded, so large entries
of the three-dimensional clock need not lie in the coefficient ring.
-/

namespace MatrixMortality.ReturnHinge.Hinge

variable {q x t d b : ℚ} {s : Place q} {p : Hinge}

/-- Three local tests on the clock. -/
structure Tuned (p : Hinge) (s : Place q) : Prop where
  /-- The reflection offset vanishes to the required precision. -/
  edge : Reads s 8 p.a (-1)
  /-- The diagonal scaling starts at q. -/
  slope : Reads s 2 p.h q
  /-- The inverse trace starts in degree six. -/
  trace : Reads s 7 p.theta⁻¹ (q^6*(-1))

namespace Tuned

theorem edgeInv (u : p.Tuned s) : Reads s 8 p.a⁻¹ (-1) := by
  have inv : (-1 : ℚ)⁻¹ ∈ s.ring := by simp
  simpa using u.edge.inv (by decide) (by norm_num) inv

theorem offset (u : p.Tuned s) : Reads s 8 p.delta 0 := by
  simpa [delta] using u.edge.sub u.edgeInv

theorem denominator (u : p.Tuned s) : Reads s 8 (1+p.a^2) 2 :=
  (Reads.one.add (u.edge.pow 2)).alter (by norm_num)

theorem wet (u : p.Tuned s) : Reads s 1 p.h 0 :=
  u.slope.coarsen (by decide) (by simpa using Reads.tail (s := s) 1)

theorem small (u : p.Tuned s) : Reads s 6 p.theta⁻¹ 0 :=
  u.trace.coarsen (by decide) (by simpa using (Reads.tail (s := s) 6).neg)

theorem loss_lead (u : p.Tuned s) : Reads s 7 p.loss (q^6*(-1/2)) := by
  have w := ((u.edge.pow 2).lower (show 1 ≤ 8 by decide)).mul (Reads.one.add u.wet)
  have z := w.div (u.denominator.lower (by decide)) (by decide) (by norm_num) s.half
  rw [show p.loss = p.theta⁻¹ * (p.a^2*(1+p.h)/(1+p.a^2)) by
    simp only [loss,div_eq_mul_inv,mul_inv_rev]; ring]
  exact (u.trace.lead u.edge.ref z).alter (by ring)

theorem loss_small (u : p.Tuned s) : Reads s 6 p.loss 0 := by
  have tail := (Reads.tail (s := s) 6).mul (Reads.exact_of (s.ring.neg_mem s.half))
  exact u.loss_lead.coarsen (by decide) (by simpa [div_eq_mul_inv] using tail)

theorem gain_small (u : p.Tuned s) : Reads s 12 p.gain 0 := by
  have w := u.slope.mul ((u.edge.pow 2).lower (by decide))
  have z := w.div (u.denominator.lower (by decide)) (by decide) (by norm_num) s.half
  have tail := (u.small.vanish u.small).mul (Reads.exact_of z.integral)
  rw [show p.gain = p.theta⁻¹*p.theta⁻¹*(p.h*p.a^2/(1+p.a^2)) by
    simp only [gain,div_eq_mul_inv,mul_inv_rev]; ring]
  exact tail.alter (zero_mul _)

theorem lower_four (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring) :
    Reads s 6 (p.lower x 3) 1 := by
  have a := u.edge.integral
  have h := u.slope.integral
  have val := s.ring.sub_mem
    (s.ring.add_mem (s.ring.mul_mem (s.ring.pow_mem a 3) hx)
      (s.ring.mul_mem (s.ring.pow_mem a 2) (s.ring.add_mem s.ring.one_mem h)))
    (s.ring.mul_mem (s.ring.mul_mem a h) hx)
  have inv := u.denominator.inv (by decide) (by norm_num) s.half
  rw [(f.fourth x).1,div_eq_mul_inv,mul_inv_rev,← mul_assoc]
  have tail := ((Reads.exact_of val).mul u.small).mul (Reads.exact_of inv.integral)
  exact (Reads.one.sub tail).alter (by ring)

private def correction (p : Hinge) (x : ℚ) :=
  (p.a^4*x+p.a^3-p.a*p.h+p.h*x)/(1+p.a^2)

private theorem drift (f : p.Focus t d) :
    p.upper x 3 = p.delta - p.theta⁻¹ * correction p x := by
  rw [(f.fourth x).2]
  simp only [correction,div_eq_mul_inv,mul_inv_rev]
  ring

private theorem correction_read (u : p.Tuned s) (hx : Reads s 2 x b) :
    Reads s 2 (correction p x) ((b-1+q+q*b)/2) := by
  have a := u.edge.lower (show 2 ≤ 8 by decide)
  have w := ((((a.pow 4).mul hx).add (a.pow 3)).sub (a.mul u.slope)).add (u.slope.mul hx)
  exact (w.div (u.denominator.lower (by decide)) (by decide) (by norm_num) s.half).alter
    (by ring)

theorem upper_four (u : p.Tuned s) (f : p.Focus t d) (hx : Reads s 1 x b) :
    Reads s 7 (p.upper x 3) (q^6*((b-1)/2)) := by
  have a := u.edge.lower (show 1 ≤ 8 by decide)
  have w := ((((a.pow 4).mul hx).add (a.pow 3)).sub (a.mul u.wet)).add (u.wet.mul hx)
  have e := w.div (u.denominator.lower (by decide)) (by decide) (by norm_num) s.half
  rw [drift f]
  exact ((u.offset.lower (by decide)).sub (u.trace.lead u.edge.ref e)).alter (by ring)

theorem upper_four_fine (u : p.Tuned s) (f : p.Focus t d) (hb : b ∈ s.ring)
    (hx : Reads s 2 x (1+q*b)) :
    Reads s 8 (p.upper x 3) (q^7*((b+2)/2)) := by
  have two : (2 : ℚ) ∈ s.ring := by simp
  have extra := (Reads.tail (s := s) 2).mul (Reads.exact_of (s.ring.mul_mem hb s.half))
  have e : Reads s 2 (correction p x) (q^1*((b+2)/2)) := by
    refine (u.correction_read hx).trans ?_
    have k := (Reads.exact_of (s.ring.mul_mem (s.ring.pow_mem s.small 1)
      (s.ring.mul_mem (s.ring.add_mem hb two) s.half))).add extra
    convert k using 1 <;> ring
  have ref : (b+2)/2 ∈ s.ring := by
    rw [div_eq_mul_inv]
    exact s.ring.mul_mem (s.ring.add_mem hb two) s.half
  obtain ⟨v,hv,dv⟩ := e.factor (m := 1) (n := 1) ref
  obtain ⟨l,hl,dl⟩ := u.trace.factor (m := 1) (n := 6) u.edge.ref
  rw [drift f,hv,hl,mul_mul_mul_comm,← pow_add]
  exact (u.offset.sub ((dl.mul dv).shift 7)).alter (by ring)

theorem upper_five (u : p.Tuned s) (f : p.Focus t d) (hx : x ∈ s.ring) :
    Reads s 7 (p.upper x 4) (q^6*(-1/2)) := by
  have w := Reads.exact_of (s := s) (n := 1) hx
  have prev : Reads s 1 (p.upper x 2) (0-x) := (u.offset.lower (by decide)).sub w
  have low := u.loss_lead.lead (by simpa [div_eq_mul_inv] using s.ring.neg_mem s.half) prev
  have atTwo : p.upper x 1 ∈ s.ring := by
    change -(1+p.a*x)/p.a ∈ s.ring
    rw [div_eq_mul_inv]
    exact s.ring.mul_mem (s.ring.neg_mem (s.ring.add_mem s.ring.one_mem
      (s.ring.mul_mem u.edge.integral hx))) u.edgeInv.integral
  have tail := (u.gain_small.lower (show 7 ≤ 12 by decide)).mul (Reads.exact_of atTwo)
  rw [p.upper_follows x 1]
  exact (((u.upper_four f w).sub low).add tail).alter (by ring)

end Tuned
end MatrixMortality.ReturnHinge.Hinge
