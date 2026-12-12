import Planar.Carry
import Planar.Interpreter

/-!
# The common delay and charge

Eight physical blocks represent one numerical unit. Eight is one
modulo seven, so the phase test survives rescaling.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter Sieve

variable (g : Scale)

/-- Each physical length is a multiple of eight blocks. -/
def valid (n : Nat) := ∃ p, n=8*p ∧ Legal p

theorem full (n : Nat) (h : 8*(6*g.stride) ∣ n) : valid n := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨6*g.stride*k,by ring,.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g.high _) _)⟩

theorem multiple {n m : Nat} (ok : valid n) (h : n ∣ m) : valid m := by
  obtain ⟨p,rfl,legal⟩ := ok
  obtain ⟨k,rfl⟩ := h
  exact ⟨p*k,mul_assoc _ _ _,legal.multiple (dvd_mul_right _ _)⟩

theorem cycle (n : Nat) : valid (n+8*(6*g.stride)) ↔ valid n := by
  constructor
  · rintro ⟨p,eq,on⟩
    have large : 6*g.stride≤p := by omega
    refine ⟨p-6*g.stride,by omega,(Legal.periodic g _).mp ?_⟩
    rwa [Nat.sub_add_cancel large]
  · rintro ⟨p,rfl,ok⟩
    exact ⟨p+6*g.stride,by omega,(Legal.periodic g _).mpr ok⟩

theorem stride_pos : 0<g.stride := by have := g.room; omega

/-- The divisibility table and time parameters of the eight controls. -/
def stencil : Stencil where
  span := 8*(6*g.stride)
  positive := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) g.stride_pos)
  aligned := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right g.color _) _
  legal := valid
  full := g.full
  multiples := multiple
  spaced _ h := by obtain ⟨p,rfl,_⟩ := h; omega
  cycle := g.cycle
  rise := 8*stepSize
  fee := 8*g.charge
  delay := 8*g.shift
  large := by unfold charge shift; omega
  shift := by
    have := boost_phase
    have := g.tint
    unfold charge; omega
  high := by have := g.enough; unfold shift; omega
  phase := by
    have := g.enough
    have := g.tint
    have : stagger%7=5 := by decide
    unfold shift; omega
  even := dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _

variable {g} {m p n : Nat}

/-- Scaling by eight is reversible, even for the two surplus arcs. -/
theorem octave (x y : Nat) : Drop (8*x) (8*y) ↔ Drop x y := by
  constructor
  · intro op
    cases op with
    | trade r eq mark =>
      rw [Nat.mul_left_comm r.den,Nat.mul_left_comm r.num] at eq
      exact .trade r (by omega) (by omega)
    | half eq _ => exact .half (by omega) (by omega)
    | level eq _ => exact .level (by omega) (by omega)
  · intro op
    cases op with
    | trade r eq mark =>
      refine .trade r ?_ (by omega)
      rw [Nat.mul_left_comm r.den,Nat.mul_left_comm r.num,eq]
    | half eq _ => exact .half (by omega) (by omega)
    | level eq _ => exact .level (by omega) (by omega)

private theorem emit (valid : Legal p) (step : g.Jump p m) :
    g.stencil.Step (8*m) (8*p) := by
  obtain ⟨_,_,go⟩ := step
  refine ⟨?_,p,rfl,valid⟩
  rcases go with rfl|⟨space,paid⟩
  · rw [Nat.mul_add]
    exact .grow
  refine .pay (show 2*(8*g.charge)<8*p by omega) ?_
  change Drop (8*m+8*g.shift) (8*p+8*g.charge)
  rw [← Nat.mul_add,← Nat.mul_add]
  exact (octave _ _).mpr paid

theorem transmit (pos : 0<p) (ok : Legal p) (path : Reaches g.Jump p m) :
    Reaches g.stencil.Step (8*m) (8*p) := by
  have lift : Reaches g.stencil.Step (8*m) (8*p) ∧ 0<m ∧ Legal m := by
    induction path with
    | refl => exact ⟨.refl _,pos,ok⟩
    | tail _ step ih =>
      exact ⟨(Reaches.single (emit ih.2.2 step)).trans ih.1,step.2.1,step.1⟩
  exact lift.1

private theorem invert (pos : 0<p) (ok : Legal p) (step : g.stencil.Step (8*p) n) :
    ∃ m, n=8*m ∧ 0<m ∧ Legal m ∧ g.Jump m p := by
  obtain ⟨op,m,eqm,yes⟩ := step
  have hi := op.pos (by omega)
  refine ⟨m,eqm,by omega,yes,ok,pos,?_⟩
  cases op with
  | grow =>
    change 8*p+8*stepSize=8*m at eqm
    exact .inl (by omega)
  | pay space law =>
    change 2*(8*g.charge)<_ at space
    change Drop (8*p+8*g.shift) (n+8*g.charge) at law
    rw [eqm,← Nat.mul_add,← Nat.mul_add] at law
    exact .inr ⟨by omega,(octave _ _).mp law⟩

theorem extract (path : Reaches g.stencil.Step (8*stepSize) (8*p)) :
    Reaches g.Jump p stepSize := by
  have take {n : Nat} (h : Reaches g.stencil.Step (8*stepSize) n) :
      ∃ m, n=8*m ∧ 0<m ∧ Legal m ∧ Reaches g.Jump m stepSize := by
    induction h with
    | refl => exact ⟨_,rfl,stepSize_pos,.inl (dvd_refl _),.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,rfl,lo,ok,run⟩ := ih
      obtain ⟨_,rfl,pos,valid,move⟩ := invert lo ok step
      exact ⟨_,rfl,pos,valid,(Reaches.single move).trans run⟩
  obtain ⟨_,eq,_,_,done⟩ := take path
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<8) eq ▸ done

theorem simulate (g : Scale) (n : Nat) :
    Reaches g.stencil.Step (8*stepSize) (8*g.input n) ↔ SourceMachine.U2Halts n := by
  obtain ⟨big,ok,_⟩ := g.opened n
  rw [← g.exact_input]
  exact ⟨extract,transmit (stepSize_pos.trans big) ok⟩

end Planar.Shuttle.Scale
