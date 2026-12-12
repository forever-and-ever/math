import Planar.Mark

/-!
# Two charges for three dials

Solving the sixth and two-fifths equations simultaneously determines
both the delay and their shared charge. The remaining equation gives
the three-fifths charge. The constants below are offsets from nine
times the bias, not additional parameters.
-/

namespace Planar.Drum.Scale
open Mortality OneCounter Sieve

variable (g : Scale)

/-- Each physical length is a multiple of nine blocks. -/
def valid (n : Nat) := ∃ p, n=9*p ∧ Legal p

theorem full (n : Nat) (h : 9*(72*g.stride) ∣ n) : valid n := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨72*g.stride*k,by ring,.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g.high _) _)⟩

theorem multiple {n m : Nat} (ok : valid n) (h : n ∣ m) : valid m := by
  obtain ⟨p,rfl,legal⟩ := ok
  obtain ⟨k,rfl⟩ := h
  exact ⟨p*k,mul_assoc _ _ _,legal.multiple (dvd_mul_right _ _)⟩

theorem cycle (n : Nat) : valid (n+9*(72*g.stride)) ↔ valid n := by
  constructor
  · rintro ⟨p,eq,on⟩
    have large : 72*g.stride≤p := by omega
    refine ⟨p-72*g.stride,by omega,(Legal.periodic g _).mp ?_⟩
    rwa [Nat.sub_add_cancel large]
  · rintro ⟨p,rfl,ok⟩
    exact ⟨p+72*g.stride,by omega,(Legal.periodic g _).mpr ok⟩

private def stagger := (54*cost .two+24-45*cost .six)/7

private def rebate : Bool → Nat
  | false => (9*(cost .two-2*cost .six)+11)/7
  | true => (3*stagger+4-9*cost .three)/5

private theorem enough : stagger+100<9*g.bias := by
  have h : stagger+100≤9*(10000*period) := by decide
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_left g.wide (by decide))

private theorem smaller (b : Bool) : rebate b<stagger := by cases b <;> decide

/-- Blocks consumed by an exit before the table is reloaded. -/
def price (b : Bool) := 9*g.bias-rebate b
/-- Displacement needed to share the sixth and two-fifths charge. -/
def delay := 9*g.bias-stagger

theorem stride_pos : 0<g.stride :=
  lt_trans (lt_of_lt_of_le (by decide : 0<1000*period) (Nat.le_add_left _ _)) g.room

/-- The arithmetic graph as a periodic table and its control parameters. -/
def stencil : Stencil where
  span := 9*(72*g.stride)
  positive := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) g.stride_pos)
  legal := valid
  full := g.full
  multiples := multiple
  spaced _ h := by obtain ⟨p,rfl,_⟩ := h; omega
  cycle := g.cycle
  rise := 9*period
  fee := g.price
  delay := g.delay
  large b := Nat.sub_le_sub_left (smaller b).le _
  shift b := by
    have := smaller b
    have := g.enough
    have : rebate b%9=8 := by cases b <;> decide
    unfold price; omega
  high := by have := g.enough; unfold delay; omega
  phase := by
    have := g.enough
    have : stagger%9=6 := by decide
    unfold delay; omega

/-- Inverse numerical edges, in units of nine blocks. -/
def Fire (r : Ratio) (p m : Nat) := r.den*(p+g.bias)+cost r=r.num*(m+g.bias)

/-- One descent or an inverse contraction, with the landing checked. -/
def Jump (p m : Nat) := Legal m ∧ 0<m ∧ (p=m+period ∨ ∃ r, g.Fire r p m)

variable {g} {r : Ratio} {m p n t : Nat}

theorem fire_iff : g.Fire r p m ↔ g.stencil.board.bill (9*m) (9*p) r := by
  have high := g.enough
  have first := smaller false
  have last := smaller true
  have six : 6*rebate false+9*cost .six=stagger+6 := by decide
  have two : 5*rebate false+9*cost .two=2*stagger+1 := by decide
  have three : 5*rebate true+9*cost .three=3*stagger+4 := by decide
  cases r <;> simp only [Fire,Ratio.num,Ratio.den,Board.bill,Stencil.board,stencil,price,delay] <;>
    omega

private theorem emit (pos : 0<p) (valid : Legal p) (step : g.Jump p m) :
    g.stencil.Step (9*m) (9*p) := by
  obtain ⟨_,_,go⟩ := step
  refine ⟨?_,p,rfl,valid⟩
  rcases go with rfl | ⟨r,arith⟩
  · rw [Nat.mul_add]
    exact .grow
  exact .contract r (by omega) (fire_iff.mp arith)

theorem transmit (pos : 0<p) (ok : Legal p) (path : Reaches g.Jump p m) :
    Reaches g.stencil.Step (9*m) (9*p) := by
  have lift : Reaches g.stencil.Step (9*m) (9*p) ∧ 0<m ∧ Legal m := by
    induction path with
    | refl => exact ⟨.refl _,pos,ok⟩
    | tail _ step ih =>
      exact ⟨(Reaches.single (emit ih.2.1 ih.2.2 step)).trans ih.1,step.2.1,step.1⟩
  exact lift.1

private theorem invert (pos : 0<p) (ok : Legal p) (step : g.stencil.Step (9*p) n) :
    ∃ m, n=9*m ∧ 0<m ∧ Legal m ∧ g.Jump m p := by
  obtain ⟨op,m,eqm,yes⟩ := step
  have hi := op.pos (by omega)
  refine ⟨m,eqm,by omega,yes,ok,pos,?_⟩
  cases op with
  | grow =>
    change 9*p+9*period=9*m at eqm
    exact .inl (by omega)
  | contract r _ bill =>
    rw [eqm] at bill
    exact .inr ⟨r,fire_iff.mpr bill⟩

theorem extract (path : Reaches g.stencil.Step (9*period) (9*p)) :
    Reaches g.Jump p period := by
  have take {n : Nat} (h : Reaches g.stencil.Step (9*period) n) :
      ∃ m, n=9*m ∧ 0<m ∧ Legal m ∧ Reaches g.Jump m period := by
    induction h with
    | refl => exact ⟨_,rfl,period_pos,.inl (dvd_refl _),.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,rfl,lo,ok,run⟩ := ih
      obtain ⟨_,rfl,pos,valid,move⟩ := invert lo ok step
      exact ⟨_,rfl,pos,valid,(Reaches.single move).trans run⟩
  obtain ⟨_,eq,_,_,done⟩ := take path
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<9) eq ▸ done


/-! If the first power after payment hits the delimiter, then
2p ≡ 3B+h modulo the stride. On the axis this fails modulo 25.
Off the axis the slot prime exceeds the positive integer 3t+h. -/
private def intercept := cost .three-(stagger+3)/9

private theorem impossible {p : Nat} (g : Scale) (live : Legal p) (c : Nat)
    (eq : 2*p=3*g.bias+intercept+360*(g.stride*c)) : False := by
  rcases live with axis|⟨t,_,_,_,ht,_,_,mark,_⟩
  · have div : 25 ∣ period := by decide
    have := div.trans axis
    have := div.trans g.offset_high
    have := div.trans (dvd_mul_of_dvd_left g.high c)
    have : intercept%25=15 := by decide
    omega
  · have step := (g.clear t ht).trans (dvd_mul_right g.stride c)
    have tag : 3*t+intercept ≡ 2*p [MOD pin t] := by
      rw [eq]
      have h := (((g.stamp t ht).mul_left 3).add_right intercept).add (step.modEq_zero_nat.mul_left 360)
      rw [mul_zero,add_zero] at h
      exact h.symm
    have bad := Nat.modEq_zero_iff_dvd.mp (tag.trans (by simpa using mark.modEq_zero_nat.mul_left 2))
    have bound : 0 < intercept ∧ intercept<400*period := by decide
    have big := large t
    unfold limit at ht
    have := Nat.le_of_dvd (by omega : 0<3*t+intercept) bad
    omega

theorem closed (g : Scale) : g.stencil.Closed := by
  rintro n ⟨p,rfl,live⟩ a b shape tie lo j pos top divides whole
  change 9*p+g.delay=a+b at shape
  change g.price true<a at lo
  change j≤b-g.price true at top
  change a-g.price true ∣ j at divides
  change 9*(72*g.stride) ∣ j at whole
  have span := Nat.le_of_dvd pos whole
  have space := g.room
  have fare : g.price true ≤ 9*g.bias := Nat.sub_le _ _
  have small : j<2*(a-g.price true) := by omega
  obtain ⟨l,eq⟩ := divides
  have low : 0<l := Nat.pos_of_mul_pos_left (eq ▸ pos)
  have one : l=1 := by
    by_contra h
    have le := Nat.mul_le_mul_left (a-g.price true) (by omega : 2≤l)
    rw [← eq,Nat.mul_comm] at le
    omega
  rw [one,mul_one] at eq
  obtain ⟨c,periodic⟩ := whole
  rw [Nat.mul_assoc 9,Nat.mul_assoc 72] at periodic
  have high := g.enough
  have last := smaller true
  have bridge : 5*rebate true+9*intercept=2*stagger+1 := by decide
  apply impossible g live c
  unfold delay at shape
  unfold price at eq lo
  omega

end Planar.Drum.Scale
