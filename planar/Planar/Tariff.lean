import Planar.Mark

/-!
# Installing the inverse graph

The physical machine adds five digits before taking a fraction and
charging the result. In biased coordinates the resulting affine
constant is exactly the dial cost.
-/

namespace Planar.Drum.Scale
open Mortality OneCounter Sieve

variable (g : Scale)

/-- Each physical length is a whole number of cells. -/
def valid (n : Nat) := ∃ p, n=13*p ∧ Legal p

theorem full (n : Nat) (h : 13*(72*g.stride) ∣ n) : valid n := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨72*g.stride*k,by ring,.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g.high _) _)⟩

theorem multiple {n m : Nat} (ok : valid n) (h : n ∣ m) : valid m := by
  obtain ⟨p,rfl,legal⟩ := ok
  obtain ⟨k,rfl⟩ := h
  exact ⟨p*k,mul_assoc _ _ _,legal.multiple (dvd_mul_right _ _)⟩

theorem cycle (n : Nat) : valid (n+13*(72*g.stride)) ↔ valid n := by
  constructor
  · rintro ⟨p,eq,on⟩
    have large : 72*g.stride≤p := by omega
    refine ⟨p-72*g.stride,by omega,(Legal.periodic g _).mp ?_⟩
    rwa [Nat.sub_add_cancel large]
  · rintro ⟨p,rfl,ok⟩
    exact ⟨p+72*g.stride,by omega,(Legal.periodic g _).mpr ok⟩

/-- A positive charge payable after each contraction. -/
def price (r : Ratio) := (13*((r.den-r.num)*g.bias+cost r)+5*r.num)/r.den

theorem priced (r : Ratio) :
    100≤g.price r ∧ r.den*g.price r=13*((r.den-r.num)*g.bias+cost r)+5*r.num := by
  have div : r.den ∣ g.bias := (dvd_mul_of_dvd_left
    (by cases r <;> decide : r.den ∣ 360) period).trans g.offset
  have exactPay : r.den*g.price r=13*((r.den-r.num)*g.bias+cost r)+5*r.num := by
    refine Nat.mul_div_cancel' ?_
    rw [Nat.mul_add,Nat.add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right div _) _) (cost_low r)
  have big : 600≤cost r := by cases r <;> decide
  have dn : r.den≤6 := by cases r <;> decide
  refine ⟨?_,exactPay⟩
  apply Nat.le_of_mul_le_mul_left _ (den_pos r)
  rw [exactPay]
  have := Nat.mul_le_mul_right 100 dn
  omega

theorem stride_pos : 0<g.stride :=
  lt_trans (lt_of_lt_of_le (by decide : 0<1000*period) (Nat.le_add_left _ _)) g.room

/-- One vertical translation and one menu of three contractions. -/
def stencil : Stencil where
  span := 72*g.stride
  positive := Nat.mul_pos (by decide) g.stride_pos
  legal := valid
  full := g.full
  multiples := multiple
  spaced _ h := by obtain ⟨p,rfl,_⟩ := h; omega
  cycle n _ := g.cycle n
  rise := 13*period
  fee := g.price
  margin r := (g.priced r).1
  shift := by
    have h := (g.priced .three).2
    change 5*g.price .three=13*(_+_)+5*3 at h
    omega

theorem closed : g.stencil.Closed := by
  intro n m ok op
  obtain ⟨k,rfl,_⟩ := ok
  cases op with
  | grow => change 13 ∣ 13*k+13*period; omega
  | contract r _ eq bill =>
    have fare := (g.priced r).2
    change m+g.price r=_ at bill
    have co : Nat.Coprime 13 r.den := by cases r <;> decide
    apply co.dvd_of_dvd_mul_left
    have rel : r.den*m + (13*((r.den-r.num)*g.bias+cost r)+5*r.num) = r.num*(13*k+5) := by
      rw [← fare, ← Nat.mul_add, bill, eq, Nat.mul_left_comm]
    rw [← Nat.add_assoc, Nat.mul_add r.num, Nat.mul_comm 5 r.num] at rel
    exact (Nat.dvd_add_left (dvd_mul_right _ _)).mp
      (by rw [Nat.add_right_cancel rel]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

/-- Inverse numerical edges, in units of thirteen digits. -/
def Fire (r : Ratio) (p m : Nat) := r.den*(p+g.bias)+cost r=r.num*(m+g.bias)

/-- One descent or an inverse contraction, with the landing checked. -/
def Jump (p m : Nat) := Legal m ∧ 0<m ∧ (p=m+period ∨ ∃ r, g.Fire r p m)

variable {g} {r : Ratio} {m p n t : Nat}

theorem fire_iff : g.Fire r p m ↔ r.den*(13*p+g.price r)=r.num*(13*m+5) := by
  have le : r.num≤r.den := by cases r <;> decide
  let v := (r.den-r.num)*g.bias+cost r
  have eq : r.den*g.bias+cost r=r.num*g.bias+v := by
    dsimp [v]
    rw [← Nat.add_assoc,← Nat.add_mul,Nat.add_sub_of_le le]
  unfold Fire
  rw [Nat.mul_add r.den p,Nat.mul_add r.num m,Nat.add_assoc,eq,Nat.add_comm (r.num*g.bias),← Nat.add_assoc,Nat.add_right_cancel_iff]
  rw [Nat.mul_add r.den (13*p),(g.priced r).2,Nat.mul_add r.num (13*m),Nat.mul_comm 5 r.num,
    ← Nat.add_assoc (r.den*(13*p)),Nat.add_right_cancel_iff,Nat.mul_left_comm r.den,
    Nat.mul_left_comm r.num,← Nat.mul_add,Nat.mul_right_inj (by decide : (13:Nat)≠0)]

private theorem emit (pos : 0<p) (valid : Legal p) (step : g.Jump p m) :
    g.stencil.Step (13*m) (13*p) := by
  obtain ⟨_,yes,go⟩ := step
  refine ⟨?_,p,rfl,valid⟩
  rcases go with rfl | ⟨r,arith⟩
  · rw [Nat.mul_add]
    exact .grow
  have bill := fire_iff.mp arith
  have dv : r.den ∣ 13*m+5 := by
    have co : Nat.Coprime r.den r.num := by cases r <;> decide
    exact co.dvd_of_dvd_mul_left ⟨_,bill.symm⟩
  obtain ⟨d,h⟩ := dv
  refine .contract r (d := d) (by omega) h ?_
  change 13*p+g.price r=r.num*d
  rw [h,Nat.mul_left_comm r.num] at bill
  exact Nat.eq_of_mul_eq_mul_left (den_pos r) bill

theorem transmit (pos : 0<p) (ok : Legal p) (path : Reaches g.Jump p m) :
    Reaches g.stencil.Step (13*m) (13*p) := by
  have lift : Reaches g.stencil.Step (13*m) (13*p) ∧ 0<m ∧ Legal m := by
    induction path with
    | refl => exact ⟨.refl _,pos,ok⟩
    | tail _ step ih =>
      exact ⟨(Reaches.single (emit ih.2.1 ih.2.2 step)).trans ih.1,step.2.1,step.1⟩
  exact lift.1

private theorem invert (pos : 0<p) (ok : Legal p) (step : g.stencil.Step (13*p) n) :
    ∃ m, n=13*m ∧ 0<m ∧ Legal m ∧ g.Jump m p := by
  obtain ⟨op,m,eqm,yes⟩ := step
  have hi := op.pos (by omega)
  refine ⟨m,eqm,by omega,yes,ok,pos,?_⟩
  cases op with
  | grow =>
    change 13*p+13*period=13*m at eqm
    exact .inl (by omega)
  | contract r _ eq bill =>
    refine .inr ⟨r,fire_iff.mpr ?_⟩
    rw [eqm] at bill
    change 13*m+g.price r=_ at bill
    rw [bill,eq,Nat.mul_left_comm]

theorem extract (path : Reaches g.stencil.Step (13*period) (13*p)) :
    Reaches g.Jump p period := by
  have take {n : Nat} (h : Reaches g.stencil.Step (13*period) n) :
      ∃ m, n=13*m ∧ 0<m ∧ Legal m ∧ Reaches g.Jump m period := by
    induction h with
    | refl => exact ⟨_,rfl,period_pos,.inl (dvd_refl _),.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,rfl,lo,ok,run⟩ := ih
      obtain ⟨_,rfl,pos,valid,move⟩ := invert lo ok step
      exact ⟨_,rfl,pos,valid,(Reaches.single move).trans run⟩
  obtain ⟨_,eq,_,_,done⟩ := take path
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<13) eq ▸ done

end Planar.Drum.Scale
