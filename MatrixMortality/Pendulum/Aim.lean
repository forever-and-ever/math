import MatrixMortality.Pendulum.Phase

/-!
# Solving the last congruence

On the eventual image of multiplication by B, a factor B can be
cancelled. This is the only reason the terminal exponent was selected
to high order.
-/

namespace MatrixMortality.Echo

section
variable {S : Type} [CommRing S] [Finite S]

omit [Finite S] in
private theorem divide_both {g c u v : S} (cp : IsCoprime v c)
    (first : g ∣ v) (second : g ∣ c*u) : g∣u := by
  obtain ⟨k,h⟩ := first
  obtain ⟨x,y,e⟩ := cp
  have cop : IsCoprime g c :=
    ⟨x*k,y,by rw [h] at e; linear_combination e⟩
  exact cop.dvd_of_dvd_mul_left second

theorem aim (onto : Function.Surjective (fun n : ℕ => (n:S)))
    {B C K r h t w u : S} {n : ℕ} (rise : B^(n+1)∣B^n)
    (high : B^n∣t) (factor : h=B*t) (part : K∣B)
    (unit : IsUnit r) (cop : IsCoprime w C) (base : t∣w-C*u) :
    ∃ l : S, w-l*h*r^2*C*K ∣ u := by
  obtain ⟨l,first,second⟩ := select_generator onto w (-(h*r^2*C*K))
  let g := w-l*h*r^2*C*K
  have same : w+l* -(h*r^2*C*K)=g := by unfold g; ring
  rw [same] at first second
  have divides : g ∣ h*K := by
    refine divide_both cop first ?_
    have two : g∣r^2*(C*(h*K)) := by
      rw [show r^2*(C*(h*K))=h*r^2*C*K by ring]
      exact dvd_neg.mp second
    obtain ⟨e,he⟩ := isUnit_iff_exists_inv'.mp (unit.pow 2)
    simpa only [← mul_assoc,he,one_mul] using dvd_mul_of_dvd_right two e
  have reduce : g ∣ t := by
    obtain ⟨d,hd⟩ := rise
    obtain ⟨a,ha⟩ := high
    have step : t=h*d := by
      rw [factor,ha]
      rw [pow_succ] at hd
      linear_combination a*hd
    have again : t=h*B*d^2 := by
      calc
        t = h*d := step
        _ = h*B*d^2 := by
          conv => lhs; rw [factor,step]
          ring
    rw [again]
    exact dvd_mul_of_dvd_left (divides.trans (mul_dvd_mul_left _ part)) _
  exact ⟨l,divide_both cop first ((dvd_sub_right first).mp (reduce.trans base))⟩

end

namespace Beacon
variable (p : Beacon)

/-- Any finite congruence can be solved with a finite upper bound on
the natural parameter chosen in the last step. -/
theorem target (j : ℕ) {u m : p.coins} (nz : m≠0) :
    ∃ (bound k : ℕ) (h t : p.coins),
      p.rate^(2*p.b*j+p.stride*k)=1+(1+p.rate)*h ∧
      h=p.orbit*t ∧
      ∀ w : p.coins, 1+p.rate ∣ w-h → t ∣ w-(1+p.rate)*u →
        ∃ (l : ℕ) (a : p.coins), l<bound ∧
          m ∣ (w-l*h*p.rate^2*(1+p.rate)*(p.rate-1))*a-u := by
  obtain ⟨S,s,fin,f,onto,same⟩ := p.test nz
  obtain ⟨bound,low,zero⟩ := p.finite_index nz f (by
    simpa only [map_zero] using (same m 0).mpr (by simp))
  obtain ⟨n,rise⟩ := plateau (f p.orbit)
  obtain ⟨k,h,phase,cop,t,ht⟩ := p.phase_choice j n
  let v := p.orbit^n*t
  have split : h=p.orbit*v := by rw [ht,pow_succ',mul_assoc]
  refine ⟨bound,k,h,v,phase,split,?_⟩
  intro w prime regular
  have high : p.orbit^n∣v := dvd_mul_right _ _
  have part : p.rate-1∣p.orbit := cycle_mod _ _
  obtain ⟨l,a,ha⟩ := aim onto rise (by simpa using map_dvd f high)
    (show f h=f p.orbit*f v by rw [split,map_mul]) (map_dvd f part)
    (p.rate_unit.map f) ((coprime_lift cop prime).map f)
    (by simpa using map_dvd f regular)
  obtain ⟨i,hi⟩ := onto l
  obtain ⟨ii,hii⟩ := small_cast low zero i
  obtain ⟨y,hy⟩ := onto a
  refine ⟨ii.val,y,ii.isLt,(same _ _).mp ?_⟩
  have v1 : (ii.val:S)=l := by simpa using hii.trans (by simpa using hi : ((i:ℤ):S)=l)
  have v2 : (y:S)=a := hy
  simp only [map_mul,map_sub,map_natCast,map_pow,map_add,map_one,v1,v2]
  simpa using ha.symm

end Beacon
end MatrixMortality.Echo
