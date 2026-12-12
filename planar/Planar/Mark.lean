import Planar.Flywheel

/-!
# Reading the exponents by divisibility alone

A landing is above 200D, and no arithmetic step can leave above 100D.
Choose a representative on the way down congruent to −1 modulo six.
Here the test 2 ∣ p says that y is odd; 3 ∣ p says that y is one
modulo three. Both are divisibility tests on the length p.
-/

namespace Planar.Shuttle

/-- The divisor enforced on a marked slot. -/
def Check.divisor : Check → Nat
  | .free => 1
  | .left => 2
  | .right => 3

/-- The selected lifts in the compulsory interval. -/
def Inspect (t : Nat) := 100*stepSize≤t ∧ t≤110*stepSize ∧ t%6=5

/-- An axis or a marked slot. Every condition is preserved by taking multiples. -/
def Legal (p : Nat) := stepSize ∣ p ∨
  ∃ t h, t≤limit ∧ Lit (angle t) h ∧ pin t ∣ p ∧ (Inspect t → h.divisor ∣ p)

variable {p m t j a b y : Nat} {g : Scale} {h : Check}

theorem Legal.multiple (ok : Legal p) (d : p ∣ m) : Legal m := by
  rcases ok with done|⟨t,h,ht,rule,mark,test⟩
  · exact .inl (done.trans d)
  · exact .inr ⟨t,h,ht,rule,mark.trans d,fun c => (test c).trans d⟩

theorem Legal.periodic (g : Scale) (p : Nat) : Legal (p+6*g.stride) ↔ Legal p := by
  have done : stepSize ∣ 6*g.stride := dvd_mul_of_dvd_right g.high _
  have mark {t : Nat} (h : t≤limit) : pin t ∣ 6*g.stride :=
    dvd_mul_of_dvd_right (g.clear t h) _
  have div (h : Check) : h.divisor ∣ 6*g.stride :=
    dvd_mul_of_dvd_left (by cases h <;> decide) _
  constructor
  · rintro (d|⟨t,h,b,l,d,test⟩)
    · exact .inl ((Nat.dvd_add_left done).mp d)
    · exact .inr ⟨t,h,b,l,(Nat.dvd_add_left (mark b)).mp d,
        fun c => (Nat.dvd_add_left (div h)).mp (test c)⟩
  · rintro (d|⟨t,h,b,l,d,test⟩)
    · exact .inl (dvd_add d done)
    · exact .inr ⟨t,h,b,l,dvd_add d (mark b),fun c => dvd_add (test c) (div h)⟩

theorem checkpoint (top : 200*stepSize≤t) :
    ∃ j<t, j ≡ t [MOD stepSize] ∧ Inspect j := by
  let x := t%stepSize
  let k := 5-(x+100)%6
  have small : x<stepSize := Nat.mod_lt _ stepSize_pos
  have high : k≤5 := Nat.sub_le _ _
  have room : k*stepSize≤5*stepSize := Nat.mul_le_mul_right _ high
  have step : k*stepSize ≡ k [MOD 6] := by
    simpa only [mul_one] using (show stepSize ≡ 1 [MOD 6] from stepSize_low).mul_left k
  have start : 100*stepSize ≡ 100 [MOD 6] := by decide
  have low : 100*stepSize≤x+100*stepSize+k*stepSize :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have bound : x+100*stepSize+k*stepSize≤110*stepSize :=
    (Nat.add_le_add (Nat.add_le_add_right small.le _) room).trans (by decide)
  have earlier := bound.trans_lt ((by decide : 110*stepSize<200*stepSize).trans_le top)
  refine ⟨x+100*stepSize+k*stepSize,earlier,?_,low,bound,?_⟩
  · have a : x ≡ t [MOD stepSize] := Nat.mod_mod _ _
    have b := (dvd_mul_left stepSize 100).modEq_zero_nat
    have c := (dvd_mul_left stepSize k).modEq_zero_nat
    simpa only [add_zero] using (a.add b).add c
  · exact Eq.trans ((start.add_left x).add step) (by unfold k; omega)

namespace Scale
/-- A physical number and its bias, data and slot. -/
def Code (g : Scale) (p y t : Nat) := p+g.bias=g.stride*y+t

theorem offset_low (g : Scale) : 6 ∣ g.bias :=
  (dvd_mul_right 6 stepSize).trans g.offset

theorem offset_high (g : Scale) : stepSize ∣ g.bias := (dvd_mul_left _ _).trans g.offset

theorem Code.residue (h : g.Code p y t) : p ≡ y+t [MOD 6] := by
  have zero := (g.offset_low.modEq_zero_nat.add_left p)
  rw [Nat.add_zero,h] at zero
  refine zero.symm.trans (Nat.ModEq.add_right _ ?_)
  simpa only [one_mul] using (show g.stride ≡ 1 [MOD 6] from g.low).mul_right y

theorem Code.vertical (h : g.Code p y t) : p ≡ t [MOD stepSize] := by
  have zero := (g.offset_high.modEq_zero_nat.add_left p)
  rw [Nat.add_zero,h] at zero
  exact zero.symm.trans (by simpa only [zero_add] using
    ((dvd_mul_of_dvd_left g.high y).modEq_zero_nat.add_right t))

theorem Code.stamped (h : g.Code p y t) (low : t≤limit) : pin t ∣ p := by
  have tag := ((g.clear t low).modEq_zero_nat.mul_right y).add_right t
  rw [← h,zero_mul,zero_add] at tag
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel (g.stamp t low)
    (by rw [zero_add]; exact tag))

theorem Code.legal (src : g.Code p (data a b) t) (bound : t≤limit)
    (live : Live (angle t) a b) : Legal p := by
  obtain ⟨h,lit,ok⟩ := live
  refine .inr ⟨t,h,bound,lit,src.stamped bound,?_⟩
  rintro ⟨_,_,test⟩
  have eq := src.residue
  unfold Nat.ModEq at eq
  cases h with
  | free => exact one_dvd _
  | left =>
    change 2 ∣ p
    obtain rfl : a=0 := ok
    have rem : 3^b ≡ 1 [MOD 2] := by
      simpa using (show 3 ≡ 1 [MOD 2] from rfl).pow b
    simp only [data,pow_zero,one_mul] at eq
    unfold Nat.ModEq at rem
    omega
  | right =>
    change 3 ∣ p
    obtain ⟨rfl,k,rfl⟩ := ok
    have rem : 4^k ≡ 1 [MOD 3] := by
      simpa using (show 4 ≡ 1 [MOD 3] from rfl).pow k
    simp only [data,pow_zero,mul_one,pow_mul,show (2:Nat)^2=4 by rfl] at eq
    unfold Nat.ModEq at rem
    omega

theorem Code.collected (src : g.Code p (data a b) t) (ask : Inspect t)
    (div : h.divisor ∣ p) : h.Holds a b := by
  have eq := src.residue
  have test := ask.2.2
  unfold Nat.ModEq at eq
  cases h with
  | free => trivial
  | left =>
    change 2 ∣ p at div
    have bad : 2 ∣ data a b → False := by omega
    exact Nat.eq_zero_of_not_pos fun pos =>
      bad (dvd_mul_of_dvd_left (dvd_pow_self 2 pos.ne') _)
  | right =>
    change 3 ∣ p at div
    have bad : 3 ∣ data a b → False := by omega
    exact Nat.eq_zero_of_not_pos fun pos =>
      bad (dvd_mul_of_dvd_right (dvd_pow_self 3 pos.ne') _)

/-- Cleared fraction equation in the computing direction. -/
def Fire (g : Scale) (r : Ratio) (p m : Nat) :=
  r.den*(p+g.bias)+cost r=r.num*(m+g.bias)

/-- Net charge at the exit, in units of eight blocks. -/
def charge (g : Scale) := g.bias+boost

/-- Launch delay in the same units as the charge. -/
def shift (g : Scale) := g.bias-stagger

theorem enough (g : Scale) : stagger+100<g.bias :=
  lt_of_le_of_lt (by decide : stagger+100≤10000*stepSize) g.wide

theorem fire_iff (g : Scale) (r : Ratio) :
    g.Fire r p m ↔ r.den*(p+g.charge)=r.num*(m+g.shift) := by
  have high := g.enough
  have two : 3*boost+2*stagger=cost .two := by decide
  have three : 4*boost+3*stagger=cost .three := by decide
  cases r <;> simp only [Fire,Ratio.num,Ratio.den,charge,shift] <;> omega

/-- One descent or an inverse paid exit, with the landing checked.
Payment leaves more than two charges on the tape. -/
def Jump (g : Scale) (p m : Nat) :=
  Legal m ∧ 0<m ∧ (p=m+stepSize ∨ 2*g.charge<p ∧ Drop (m+g.shift) (p+g.charge))

end Scale
end Planar.Shuttle
