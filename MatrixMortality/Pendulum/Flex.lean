import MatrixMortality.Pendulum.Neutral

/-!
# Adjusting the cost without disturbing the output

Two neutral blocks have the same effect on clock gains and output.
Their costs differ by 2(r+1)(r−1). Since 2 is a unit, they reach
all costs divisible by r+1, since the residual cost generates the
quotient by r−1.
-/

namespace MatrixMortality.Echo
open RationalBlock

section
variable {S : Type} [CommRing S] [Finite S]

omit [Finite S] in
private theorem translate_all (onto : Function.Surjective (fun n : ℕ => (n:S)))
    (A : S → Prop) (d : S) (step : ∀ z, A z → A (z+d)) (z : S) (hz : A z) (t : S) :
    A (z+t*d) := by
  obtain ⟨i,rfl⟩ := onto t
  dsimp only
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact step _ ih

theorem fill (onto : Function.Surjective (fun n : ℕ => (n:S))) (A : S → Prop)
    {d c r : S} (unit : IsUnit r) (cop : IsCoprime c d) (cycle : d∣r-1)
    (base : A 0) (fst : ∀ z, A z → A (c+r*z))
    (snd : ∀ z, A z → A (c+d+r*z)) (x : S) : A x := by
  let f : {z // A z} → {z // A z} := fun z => ⟨_,fst _ z.property⟩
  have inj : Function.Injective f := by
    intro a b eq
    exact Subtype.ext (unit.mul_left_cancel (add_left_cancel
      (show c+r*a.val=c+r*b.val from congrArg Subtype.val eq)))
  have shift (z : S) (hz : A z) : A (z+d) := by
    obtain ⟨u,eq⟩ := Finite.surjective_of_injective inj ⟨z,hz⟩
    have hit : c+r*u.val=z := congrArg Subtype.val eq
    rw [← hit,add_right_comm]
    exact snd _ u.property
  have walk (z : S) (hz : A z) : A (z+c) := by
    obtain ⟨k,hk⟩ := cycle
    have eq : z+c=c+r*z+(-k*z)*d := by linear_combination -z*hk
    rw [eq]
    exact translate_all onto A d shift _ (fst _ hz) _
  obtain ⟨a,b,h⟩ := cop
  have eq : x=0+x*a*c+x*b*d := by linear_combination -x*h
  rw [eq]
  exact translate_all onto A d shift _ (translate_all onto A c walk _ base _) _

end

namespace Beacon
variable (p : Beacon)

/-- An ordinary word whose clocks advance together and whose output is regular. -/
def Quiet (w : List ℕ) : Prop :=
  gain p.r w=p.r^w.length ∧
  (p.b:ℚ)*pulse p.r w=(p.r^w.length-1)*p.bias p.r

/-- Cost of an ordinary word, without extrapolating its first wait. -/
def price (w : List ℕ) := value p.r w+(p.r^w.length-1)*p.readout p.scale 0

theorem price_append (w k : List ℕ) :
    p.price (w++k)=p.price w+p.r^w.length*p.price k := by
  simp only [price,value_append,List.length_append,pow_add]
  ring

theorem bar_quiet : p.Quiet p.bar := by
  rw [Quiet,p.bar_length]
  exact ⟨p.bar_gain,p.bar_pulse⟩

theorem Quiet.append {p : Beacon} {w k : List ℕ}
    (a : p.Quiet w) (b : p.Quiet k) : p.Quiet (w++k) := by
  rw [Quiet,List.length_append,gain_append,pulse_append,a.1,b.1,pow_add]
  exact ⟨rfl,by linear_combination a.2+p.r^w.length*b.2⟩

theorem flex (c z : p.coins) (nz : c≠0) :
    ∃ (w : List ℕ) (a : p.coins), p.Quiet w ∧
      p.price w=(((1+p.rate)*a:p.coins):ℚ) ∧ c∣a-z := by
  obtain ⟨S,ringS,fin,f,onto,same⟩ := p.test nz
  obtain ⟨a,cost,cop⟩ := p.bar_cost
  have normal : p.price p.bar=(((1+p.rate)*a:p.coins):ℚ) := by
    rw [price,p.bar_length,cost]
  have mod : p.rate-1∣p.R-1 := by
    exact ⟨_,by rw [mul_comm]; exact (geom_sum_mul p.rate p.span).symm⟩
  let A := fun x : S => ∃ (w : List ℕ) (e : p.coins), p.Quiet w ∧
    p.price w=(((1+p.rate)*e:p.coins):ℚ) ∧ f e=x
  have push (k : List ℕ) (e : p.coins) (quiet : p.Quiet k)
      (size : k.length=p.span) (paid : p.price k=(((1+p.rate)*e:p.coins):ℚ))
      (x : S) (mem : A x) : A (f e+f p.R*x) := by
    obtain ⟨w,t,hw,ht,rfl⟩ := mem
    refine ⟨k++w,e+p.R*t,quiet.append hw,?_,by rw [map_add,map_mul]⟩
    rw [price_append,paid,ht,size]
    simp
    ring
  have changed : p.Quiet (p.move 0 p.bar) := by
    have eq := p.bar_opens.move_pulse (by decide : 0≤3)
    rw [Quiet,p.bar_opens.move_length,eq.1,eq.2]
    exact p.bar_quiet
  have alt : p.price (p.move 0 p.bar)=
      (((1+p.rate)*(a+2*(p.rate-1)):p.coins):ℚ) := by
    rw [price,p.bar_opens.move_value (by decide),p.bar_opens.move_length,p.bar_length]
    simp
    simp at cost
    linear_combination cost
  have unit : IsCoprime a 2 := by
    obtain ⟨v,h⟩ := isUnit_iff_exists_inv'.mp p.two_unit
    exact ⟨0,v,by rw [zero_mul,zero_add,h]⟩
  have reach : A (f z) := by
    refine fill onto A (p.R_unit.map f)
      ((unit.mul_right cop).map f) ?_ ?_ (push _ _ p.bar_quiet p.bar_length normal) ?_ _
    · have high := dvd_trans (show 2*(p.rate-1) ∣ p.rate-1 from
        by simpa using mul_dvd_mul_right (p.two_unit.dvd (a := 1)) (p.rate-1)) mod
      simpa using map_dvd f high
    · exact ⟨[],0,by simp [Quiet,gain,pulse],by simp [price,value],by simp⟩
    · simpa only [map_add] using push _ _ changed
        ((p.bar_opens.move_length 0).trans p.bar_length) alt
  obtain ⟨w,e,good,val,h⟩ := reach
  exact ⟨w,e,good,val,(same e z).mp h⟩

end Beacon
end MatrixMortality.Echo
