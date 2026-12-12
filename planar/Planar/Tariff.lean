import Planar.Carry
import Planar.Interpreter

/-!
# The common delay and charge

The two cleared equations have determinant seven. Solving them
simultaneously gives the offsets from seven times the bias.
-/

namespace Planar.Shuttle.Scale
open Mortality OneCounter Sieve

variable (g : Scale)

/-- Each physical length is a multiple of seven blocks. -/
def valid (n : Nat) := ∃ p, n=7*p ∧ Legal p

theorem full (n : Nat) (h : 7*(6*g.stride) ∣ n) : valid n := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨6*g.stride*k,by ring,.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g.high _) _)⟩

theorem multiple {n m : Nat} (ok : valid n) (h : n ∣ m) : valid m := by
  obtain ⟨p,rfl,legal⟩ := ok
  obtain ⟨k,rfl⟩ := h
  exact ⟨p*k,mul_assoc _ _ _,legal.multiple (dvd_mul_right _ _)⟩

theorem cycle (n : Nat) : valid (n+7*(6*g.stride)) ↔ valid n := by
  constructor
  · rintro ⟨p,eq,on⟩
    have large : 6*g.stride≤p := by omega
    refine ⟨p-6*g.stride,by omega,(Legal.periodic g _).mp ?_⟩
    rwa [Nat.sub_add_cancel large]
  · rintro ⟨p,rfl,ok⟩
    exact ⟨p+6*g.stride,by omega,(Legal.periodic g _).mpr ok⟩

private def stagger := 8*cost .two-3*cost .three
private def boost := 2*cost .three-3*cost .two

private theorem enough : stagger+100<7*g.bias := by
  have h : stagger+100≤7*(10000*stepSize) := by decide
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_left g.wide (by decide))

/-- Blocks consumed by the exit. -/
def price := 7*g.bias+boost
/-- Displacement added to the input. -/
def delay := 7*g.bias-stagger

theorem stride_pos : 0<g.stride :=
  lt_trans (lt_of_lt_of_le (by decide : 0<1000*stepSize) (Nat.le_add_left _ _)) g.room

/-- The arithmetic graph as a periodic table and its control parameters. -/
def stencil : Stencil where
  span := 7*(6*g.stride)
  positive := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) g.stride_pos)
  legal := valid
  full := g.full
  multiples := multiple
  spaced _ h := by obtain ⟨p,rfl,_⟩ := h; omega
  cycle := g.cycle
  rise := 7*stepSize
  fee := g.price
  delay := g.delay
  large := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  shift := by
    have : boost%7=3 := by decide
    unfold price; omega
  high := by have := g.enough; unfold delay; omega
  phase := by
    have := g.enough
    have : stagger%7=6 := by decide
    unfold delay; omega
  whole := dvd_mul_right _ _

variable {g} {r : Ratio} {m p n : Nat}

theorem fire_iff : g.Fire r p m ↔ g.stencil.board.bill (7*m) (7*p) r := by
  have high := g.enough
  have two : 3*boost+2*stagger=7*cost .two := by decide
  have three : 8*boost+3*stagger=7*cost .three := by decide
  cases r <;> simp only [Fire,Ratio.num,Ratio.den,Sieve.Board.bill,Stencil.board,stencil,price,delay] <;>
    omega

private theorem emit (pos : 0<p) (valid : Legal p) (step : g.Jump p m) :
    g.stencil.Step (7*m) (7*p) := by
  obtain ⟨_,_,go⟩ := step
  refine ⟨?_,p,rfl,valid⟩
  rcases go with rfl | ⟨r,arith⟩
  · rw [Nat.mul_add]
    exact .grow
  exact .contract r (by omega) (fire_iff.mp arith)

theorem transmit (pos : 0<p) (ok : Legal p) (path : Reaches g.Jump p m) :
    Reaches g.stencil.Step (7*m) (7*p) := by
  have lift : Reaches g.stencil.Step (7*m) (7*p) ∧ 0<m ∧ Legal m := by
    induction path with
    | refl => exact ⟨.refl _,pos,ok⟩
    | tail _ step ih =>
      exact ⟨(Reaches.single (emit ih.2.1 ih.2.2 step)).trans ih.1,step.2.1,step.1⟩
  exact lift.1

private theorem invert (pos : 0<p) (ok : Legal p) (step : g.stencil.Step (7*p) n) :
    ∃ m, n=7*m ∧ 0<m ∧ Legal m ∧ g.Jump m p := by
  obtain ⟨op,m,eqm,yes⟩ := step
  have hi := op.pos (by omega)
  refine ⟨m,eqm,by omega,yes,ok,pos,?_⟩
  cases op with
  | grow =>
    change 7*p+7*stepSize=7*m at eqm
    exact .inl (by omega)
  | contract r _ bill =>
    rw [eqm] at bill
    exact .inr ⟨r,fire_iff.mpr bill⟩

theorem extract (path : Reaches g.stencil.Step (7*stepSize) (7*p)) :
    Reaches g.Jump p stepSize := by
  have take {n : Nat} (h : Reaches g.stencil.Step (7*stepSize) n) :
      ∃ m, n=7*m ∧ 0<m ∧ Legal m ∧ Reaches g.Jump m stepSize := by
    induction h with
    | refl => exact ⟨_,rfl,stepSize_pos,.inl (dvd_refl _),.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,rfl,lo,ok,run⟩ := ih
      obtain ⟨_,rfl,pos,valid,move⟩ := invert lo ok step
      exact ⟨_,rfl,pos,valid,(Reaches.single move).trans run⟩
  obtain ⟨_,eq,_,_,done⟩ := take path
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<7) eq ▸ done

theorem simulate (g : Scale) (n : Nat) :
    Reaches g.stencil.Step (7*stepSize) (7*g.input n) ↔ SourceMachine.U2Halts n := by
  obtain ⟨big,ok,_⟩ := g.opened n
  rw [← g.exact_input]
  exact ⟨extract,transmit (stepSize_pos.trans big) ok⟩

end Planar.Shuttle.Scale
