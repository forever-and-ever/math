import Planar.Impact

/-!
# Paying for a contraction

The fee aligns the source key with the destination column. After this
one fixed translation the multiplicative variable is x+1.
-/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve Locks
variable (g : Gauge)

/-- Subtract the contracted distance between the launch position
and zero from the distance between the input origin and zero. -/
def price (r : Ratio) :=
  (g.stride+ramp-g.bias) -
    r.num*((g.stride+ramp+origin r-(g.bias+g.width*launch))/r.den)

theorem depth : g.width*(launch+1) ≤ g.stride :=
  Nat.mul_le_mul_left _ ((by decide : launch+1≤limit).trans g.tall.le)

theorem width_pos : 0 < g.width := lt_of_le_of_lt (Nat.zero_le _) g.size

theorem stride_pos : 0 < g.stride := Nat.mul_pos g.width_pos (lt_trans (by decide) g.tall)

theorem priced (r : Ratio) :
    0 < g.price r ∧ r.den*(g.price r+g.bias)+r.num*(g.stride+ramp+origin r)=
      r.den*(g.stride+ramp)+r.num*(g.bias+g.width*launch) := by
  have room := g.room
  have width := g.size
  have high := g.depth
  have off : 30 ∣ g.width+1 := (by decide : 30 ∣ 10800).trans g.step_low
  have base : g.bias%10800=1 := g.base_low
  have stride : 360 ∣ g.stride := ⟨g.weight,g.stride_eq⟩
  rw [Nat.mul_add,Nat.mul_one] at high
  cases r <;> simp only [price,Ratio.den,Ratio.num,origin,ramp,goal,launch] at room high ⊢ <;> omega

/-- The periodic address program for this choice of locks. -/
def program : Stencil where
  span := 60*g.stride
  positive := Nat.mul_pos (by decide) g.stride_pos
  legal := g.valid
  full := g.valid_full
  multiples := valid_multiples
  spaced _ h := by obtain ⟨n,rfl,_⟩ := h; omega
  cycle N _ := g.valid_cycle N
  skip := 14
  rise := 14*g.width
  fee r := 14*g.price r
  halfCharge := Nat.mul_pos (by decide) (g.priced _).1

theorem closed : g.program.Closed := by
  intro n m ok op
  obtain ⟨k,rfl,_⟩ := ok
  cases op with
  | slide pos eq =>
    change 14*k=m+14 at eq
    omega
  | grow => change 7 ∣ 14*k+14*g.width; omega
  | contract r _ _ eq _ bill =>
    change m+14*g.price r=_ at bill
    cases r <;> simp only [Ratio.den,Ratio.num] at eq bill <;> omega

/-- Cleared equation for a paid contraction, in normalized units. -/
def Call (r : Ratio) (n m : Nat) := r.den*(m+g.price r)=r.num*n

variable {g} {n m w c : Nat} {r : Ratio}

theorem call_step (valid : g.Legal m) (large : 100<n) (pos : 0<m)
    (move : g.Call r n m) : g.program.Step (14*n) (14*m) := by
  have dv : r.den ∣ n := by
    cases r <;> simp only [Call,Ratio.den,Ratio.num] at move ⊢ <;> omega
  obtain ⟨d,eq⟩ := dv
  refine ⟨.contract r (d := 14*d) ?_ (by omega) ?_ (by omega) ?_,m,rfl,valid⟩
  · cases r <;> simp only [Ratio.den] at eq <;> omega
  · rw [eq]; ring
  · change 14*m+14*g.price r=r.num*(14*d)
    cases r <;> simp only [Call,Ratio.den,Ratio.num] at move eq ⊢ <;> omega

theorem read_call {d : Nat} (eq : 14*n=r.den*d)
    (bill : 14*m+g.program.board.fee r=r.num*d) : g.Call r n m := by
  change 14*m+14*g.price r=r.num*d at bill
  cases r <;> simp only [Call,Ratio.den,Ratio.num] at eq bill ⊢ <;> omega

/-- Separating the two coordinates of a paid contraction. -/
theorem Call.landing (act : g.Call r n m) (code : g.Code n w c) (bound : c≤ramp+goal)
    (legal : g.Legal m) :
    g.Landing m r.den (r.den*ramp+r.num*c) (r.num*(ramp+origin r))
      (r.num*w) (r.num*launch) := by
  have cost := (g.priced r).2
  have eq : r.den*m+(r.den*ramp+r.num*c)+g.width*(r.num*launch)+r.den*g.stride=
      r.den*g.bias+r.num*(ramp+origin r)+g.width*(r.num*w)+r.num*g.stride := by
    unfold Code at code
    unfold Call at act
    linarith only [cost,act,congrArg (r.num * ·) code]
  have imp : g.Impact m r.den (r.den*ramp+r.num*c) (r.num*(ramp+origin r))
      (r.num*w) (r.num*launch) := by
    have clear (a b : Nat) : a+b*g.stride ≡ a [MOD g.stride] := by
      simp
    exact (clear _ r.den).symm.trans (eq.symm ▸ clear _ r.num)
  refine locate legal imp (by cases r <;> decide) ?_ (by cases r <;> decide)
  unfold ramp goal at bound
  cases r <;> simp only [Ratio.den,Ratio.num,limit,ramp] <;> omega

end Planar.Street.Gauge
