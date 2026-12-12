import Planar.Mark

/-!
# Installing the inverse graph

The physical machine multiplies by a fraction and then subtracts the
price. Traversing it backwards restores the price first. In biased
coordinates the resulting affine constant is exactly the dial cost.
-/

namespace Planar.Drum.Scale
open Mortality OneCounter Sieve

variable (g : Scale)

/-- A physical length occupies every other seven-digit cell. -/
def valid (n : Nat) := ∃ p, n=14*p ∧ Legal p

theorem full (n : Nat) (h : 7*(12*g.stride) ∣ n) : valid n := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨6*g.stride*k,by ring,.inl (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right g.high _) _)⟩

theorem multiple {n m : Nat} (ok : valid n) (h : n ∣ m) : valid m := by
  obtain ⟨p,rfl,legal⟩ := ok
  obtain ⟨k,rfl⟩ := h
  exact ⟨p*k,mul_assoc _ _ _,legal.multiple (dvd_mul_right _ _)⟩

theorem cycle (n : Nat) : valid (n+7*(12*g.stride)) ↔ valid n := by
  constructor
  · rintro ⟨p,eq,on⟩
    have large : 6*g.stride≤p := by omega
    refine ⟨p-6*g.stride,by omega,(Legal.periodic g _).mp ?_⟩
    rwa [Nat.sub_add_cancel large]
  · rintro ⟨p,rfl,ok⟩
    exact ⟨p+6*g.stride,by omega,(Legal.periodic g _).mpr ok⟩

/-- A positive charge payable after each contraction. -/
def price (r : Ratio) := ((r.den-r.num)*g.bias+cost r)/r.den

theorem priced (r : Ratio) :
    0<g.price r ∧ r.den*g.price r+r.num*g.bias=r.den*g.bias+cost r := by
  have div : r.den ∣ g.bias := (dvd_mul_of_dvd_left
    (by cases r <;> decide : r.den ∣ 30) period).trans g.offset
  have exactPay : r.den*g.price r=(r.den-r.num)*g.bias+cost r :=
    Nat.mul_div_cancel' (dvd_add (dvd_mul_of_dvd_right div _) (cost_low r))
  have positive := period_pos
  have big := (cost_size r).1
  cases r <;> simp only [Ratio.den,Ratio.num] at big exactPay ⊢ <;> omega

theorem stride_pos : 0<g.stride :=
  lt_trans (lt_of_lt_of_le (by decide : 0<1000*period) (Nat.le_add_left _ _)) g.room

/-- One vertical translation and one menu of four contractions. -/
def stencil : Stencil where
  span := 12*g.stride
  positive := Nat.mul_pos (by decide) g.stride_pos
  legal := valid
  full := g.full
  multiples := multiple
  spaced _ h := by obtain ⟨p,rfl,_⟩ := h; omega
  cycle n _ := g.cycle n
  rise := 14*period
  fee r := 14*g.price r
  halfCharge := Nat.mul_pos (by decide) (g.priced _).1

theorem closed : g.stencil.Closed := by
  intro n m ok op
  obtain ⟨k,rfl,_⟩ := ok
  cases op with
  | grow => change 7 ∣ 14*k+14*period; omega
  | contract r _ _ eq _ bill =>
    change m+14*g.price r=_ at bill
    cases r <;> simp only [Ratio.den,Ratio.num] at eq bill <;> omega

/-- Inverse numerical edges, in units of fourteen digits. -/
def Fire (r : Ratio) (p m : Nat) := r.den*(p+g.bias)+cost r=r.num*(m+g.bias)

/-- One descent or an inverse contraction, with the landing checked. -/
def Jump (p m : Nat) := Legal m ∧ 0<m ∧ (p=m+period ∨ ∃ r, g.Fire r p m)

variable {g} {r : Ratio} {m p n t : Nat}

theorem fire_iff : g.Fire r p m ↔ r.den*(p+g.price r)=r.num*m := by
  have bill := (g.priced r).2
  unfold Fire
  cases r <;> simp only [Ratio.den,Ratio.num] at bill ⊢ <;> omega

private theorem emit (pos : 0<p) (valid : Legal p) (step : g.Jump p m) :
    g.stencil.Step (14*m) (14*p) := by
  obtain ⟨_,yes,go⟩ := step
  refine ⟨?_,p,rfl,valid⟩
  rcases go with rfl | ⟨r,arith⟩
  · rw [Nat.mul_add]
    exact .grow
  have bill := fire_iff.mp arith
  have dv : r.den ∣ m := by
    cases r <;> simp only [Ratio.den,Ratio.num] at bill ⊢ <;> omega
  obtain ⟨d,h⟩ := dv
  refine .contract r (d := 14*d) ?_ (by omega) ?_ (by omega) ?_
  · cases r <;> simp only [Ratio.den] at h <;> omega
  · rw [h]; ring
  · change 14*p+14*g.price r=r.num*(14*d)
    cases r <;> simp only [Ratio.den,Ratio.num] at h bill ⊢ <;> omega

theorem transmit (pos : 0<p) (ok : Legal p) (path : Reaches g.Jump p m) :
    Reaches g.stencil.Step (14*m) (14*p) := by
  have lift : Reaches g.stencil.Step (14*m) (14*p) ∧ 0<m ∧ Legal m := by
    induction path with
    | refl => exact ⟨.refl _,pos,ok⟩
    | tail _ step ih =>
      exact ⟨(Reaches.single (emit ih.2.1 ih.2.2 step)).trans ih.1,step.2.1,step.1⟩
  exact lift.1

private theorem invert (pos : 0<p) (ok : Legal p) (step : g.stencil.Step (14*p) n) :
    ∃ m, n=14*m ∧ 0<m ∧ Legal m ∧ g.Jump m p := by
  obtain ⟨op,m,eqm,yes⟩ := step
  have hi := op.pos (by omega)
  refine ⟨m,eqm,by omega,yes,ok,pos,?_⟩
  cases op with
  | grow =>
    change 14*p+14*period=14*m at eqm
    exact .inl (by omega)
  | contract r _ _ eq _ bill =>
    refine .inr ⟨r,fire_iff.mpr ?_⟩
    rw [eqm] at bill
    change 14*m+14*g.price r=_ at bill
    cases r <;> simp only [Ratio.den,Ratio.num] at eq bill ⊢ <;> omega

theorem extract (path : Reaches g.stencil.Step (14*period) (14*p)) :
    Reaches g.Jump p period := by
  have take {n : Nat} (h : Reaches g.stencil.Step (14*period) n) :
      ∃ m, n=14*m ∧ 0<m ∧ Legal m ∧ Reaches g.Jump m period := by
    induction h with
    | refl => exact ⟨_,rfl,period_pos,.inl (dvd_refl _),.refl _⟩
    | tail _ step ih =>
      obtain ⟨_,rfl,lo,ok,run⟩ := ih
      obtain ⟨_,rfl,pos,valid,move⟩ := invert lo ok step
      exact ⟨_,rfl,pos,valid,(Reaches.single move).trans run⟩
  obtain ⟨_,eq,_,_,done⟩ := take path
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<14) eq ▸ done

end Planar.Drum.Scale
