import MatrixMortality.ClockFace
import MatrixMortality.ClockSignal

/-!
# The last column after a reciprocal

At complementary depths three and one the observer at depth one
forces three or five toggles. The other sees as many resets, which
would put the rest of the word outside the four possible residues.
-/

namespace MatrixMortality.Crossed

variable {R : Type} [CommRing R] {r h t m : R} {w : List Bool}

open Jet

private theorem lift_add {x y z : R} (e : z = 0) (h : x ∣ y+z) : x ∣ y := by
  simpa [e] using h

private theorem lift_sub {x y z : R} (e : z = 0) (h : x ∣ y-z) : x ∣ y := by
  simpa [e] using h

private theorem remove (f : Sharp r) (k n : ℕ) (a b : R)
    (eq : r^(n+k) ∣ r^n*((1+r*a)*b)) [IsDomain R] :
    r^k ∣ b := by
  have cop : IsCoprime r (1+r*a) := ⟨-a,1,by ring⟩
  rw [pow_add] at eq
  exact cop.pow_left.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (pow_ne_zero n f.nz)).mp eq)

private theorem cold_test [IsDomain R] (f : Sharp r) (x : R)
    (eq : r^2 ∣ (scan r w).e-r*x*(scan r w).d) :
    r ∣ x ∨ r ∣ x+1 := by
  obtain ⟨v,hv⟩ := den r w
  obtain ⟨z,hz⟩ := eq
  rw [hv] at hz
  rcases cold r w with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
  · refine .inl ⟨a-z-x*v,?_⟩
    exact mul_left_cancel₀ f.nz (by linear_combination ha - hz)
  · refine .inr ⟨a-z-x*v,?_⟩
    exact mul_left_cancel₀ f.nz (by linear_combination ha - hz)
  · exact False.elim (f.one ⟨x*(1+r*v)+r*z-a,by linear_combination hz - ha⟩)

private theorem hot_test [IsDomain R] (f : Sharp r) (x : R)
    (eq : r^2 ∣ (scan r w).e-(1+r*x)*(scan r w).d) :
    r ∣ x ∨ r ∣ x-1 := by
  obtain ⟨z,hz⟩ := eq
  match w with
  | [] =>
    simp only [scan] at hz
    exact False.elim (f.one ⟨-x-r*z,by linear_combination -hz⟩)
  | false :: w =>
    obtain ⟨v,hv⟩ := den r (false :: w)
    obtain ⟨a,ha⟩ := reset r w
    rw [hv,ha] at hz
    exact False.elim (f.one ⟨a-v-x-r*x*v-r*z,by linear_combination -hz⟩)
  | true :: w =>
    obtain ⟨v,hv⟩ := den r w
    simp only [scan, twist, hv] at hz
    rcases cold r w with ⟨a,ha⟩ | ⟨a,ha⟩ | ⟨a,ha⟩
    · have h₀ : r^2 ∣ -r*x := by
        rw [ha] at hz
        refine (dvd_sub_left (dvd_mul_of_dvd_left (dvd_refl (r^2)) z)).mp ?_
        rw [← hz]
        stripTerms
      exact .inl ((mul_dvd_mul_iff_left f.nz).mp
        (by rw [← sq]; simpa using h₀ : r*r ∣ r*x))
    · have he : (scan r w).e = -r+r^2*a := by linear_combination ha
      have h₁ : r^2 ∣ -(r*(x-1)) := by
        rw [he] at hz
        refine (dvd_sub_left (dvd_mul_of_dvd_left (dvd_refl (r^2)) z)).mp ?_
        rw [← hz]
        stripTerms
      exact .inr ((mul_dvd_mul_iff_left f.nz).mp
        (by rw [← sq]; simpa using h₁ : r*r ∣ r*(x-1)))
    · exact False.elim (f.one
        ⟨-a-((1+r*x)*(1+r^2))*(scan r w).e-x*(1+r*v)-r*(1+r*x)*(1+r*v)-r*z, by
          linear_combination -ha - hz⟩)

/-- The reciprocal address with its denominators cleared and one power removed. -/
def Echo (r : R) (w : List Bool) (b : Bool) (n k : ℕ) (t h : R) : Prop :=
  r^k*((1+r+r^2)*h*(scan r w).d) +
    (polarity b*(1+r+r^2)^2*summit r^n+r^(k+1)*h*(t+r^2))*(scan r w).e = 0

variable [IsDomain R]

private theorem odd_tail (f : Sharp r)
    (s : r ∣ t) (a : r^3 ∣ h-1)
    (g : Echo r (false :: false :: false :: w) false 0 2 t h) : False := by
  obtain ⟨x,rfl⟩ := s
  obtain ⟨y,hy⟩ := a
  have hh := eq_add_of_sub_eq hy
  have h₀ : r^2 ∣ (scan r w).e-(1+r*(-1))*(scan r w).d := by
    refine remove f 2 3 2 _ ?_
    unfold Echo at g
    refine lift_add g ?_
    simp only [scan, fall, polarity, Bool.false_eq_true, ↓reduceIte, hh, pow_zero]
    stripTerms
  rcases hot_test f _ h₀ with c | c
  · exact f.negOne c
  · exact f.two (by convert dvd_neg.mpr c using 1; ring)

private theorem even_tail (f : Sharp r)
    (s : r ∣ t) (a : r^3 ∣ h-(1-r+r^2))
    (g : Echo r (false :: false :: false :: w) false 0 2 t h) : False := by
  obtain ⟨x,rfl⟩ := s
  obtain ⟨y,hy⟩ := a
  have hh := eq_add_of_sub_eq hy
  have h₀ : r^2 ∣ (scan r w).e-r*(-2)*(scan r w).d := by
    refine remove f 2 3 2 _ ?_
    unfold Echo at g
    refine lift_add g ?_
    simp only [scan, fall, polarity, Bool.false_eq_true, ↓reduceIte, hh, pow_zero]
    stripTerms
  rcases cold_test f _ h₀ with c | c
  · exact f.two (dvd_neg.mp c)
  · exact f.negOne (by convert c using 1; ring)

omit [IsDomain R] in
theorem Sharp.four (f : Sharp r) : ¬ r ∣ 4 := fun d => f.large (d.trans ⟨3, by ring⟩)

private theorem penultimate (f : Sharp r) (s : r ∣ t)
    (a : r^4 ∣ h-(1-r+2*r^2-m*r^3))
    (g : Echo r (false :: false :: false :: w) false 0 2 t h) :
    r^3 ∣ (scan r w).e-(-r+(5-m)*r^2)*(scan r w).d := by
  obtain ⟨x,rfl⟩ := s
  obtain ⟨y,hy⟩ := a
  obtain ⟨z,hz⟩ := (triple r w).dvd
  let v := scan r (false :: false :: false :: w)
  have key : r^6 ∣ r^2*((1+r+r^2)*(1-r+2*r^2-m*r^3)*v.d)+(1+r+r^2)^2*v.e := by
    unfold Echo at g
    refine lift_sub g ?_
    change r^6 ∣ _ - (r^2*((1+r+r^2)*h*v.d)+
      (polarity false*(1+r+r^2)^2*summit r^0+r^(2+1)*h*(r*x+r^2))*v.e)
    have he : v.e = r^2*z := hz
    simp only [he, polarity, Bool.false_eq_true, ↓reduceIte, pow_zero]
    refine ⟨-((1+r+r^2)*v.d*y+(x+r)*h*z), ?_⟩
    linear_combination -(r^2*(1+r+r^2)*v.d)*hy
  refine remove f 3 3 (2+6*r) _ ?_
  refine (dvd_add_left key).mp ?_
  simp only [v, scan, fall]
  stripTerms

private theorem last_tail (f : Sharp r) (s : r ∣ t) (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (a : r^4 ∣ h-(1-r+2*r^2-m*r^3))
    (g : Echo r (false :: false :: false :: false :: w) false 0 2 t h) : False := by
  have h₀ : r^2 ∣ (scan r w).e-(1+r*(m-5))*(scan r w).d := by
    refine remove f 2 1 0 _ ?_
    refine (dvd_add_left (penultimate f s a g)).mp ?_
    simp only [scan, fall]
    stripTerms
  rcases hot_test f _ h₀ with c | c
  · rcases hm with rfl | rfl | rfl
    · exact f.three (by convert dvd_neg.mpr c using 1; ring)
    · exact f.two (by convert dvd_neg.mpr c using 1; ring)
    · exact f.negOne (by convert c using 1; ring)
  · rcases hm with rfl | rfl | rfl
    · exact f.four (by convert dvd_neg.mpr c using 1; ring)
    · exact f.three (by convert dvd_neg.mpr c using 1; ring)
    · exact f.two (by convert dvd_neg.mpr c using 1; ring)

private theorem dark (f : Sharp r) (s : r ∣ t) (a : r^2 ∣ h-1)
    (g : Echo r (true :: w) true 0 0 t h) : False := by
  obtain ⟨x,rfl⟩ := s
  obtain ⟨y,hy⟩ := a
  have hh := eq_add_of_sub_eq hy
  have h₀ : r^2 ∣ (scan r w).e-r*1*(scan r w).d := by
    refine remove f 2 0 3 _ ?_
    unfold Echo at g
    refine lift_sub g ?_
    simp only [scan, twist, polarity, ↓reduceIte, hh, pow_zero]
    stripTerms
  rcases cold_test f _ h₀ with c | c
  · exact f.one c
  · exact f.two (by convert c using 1; ring)

omit [IsDomain R] in
private theorem flare (s : r^2 ∣ t-1) (a : r^3 ∣ h-(1-m*r^2))
    (g : Echo r (true :: w) true 0 0 t h) :
    Initial r (scan r w).e 2 (m+1) := by
  obtain ⟨x,hx⟩ := s
  obtain ⟨y,hy⟩ := a
  obtain ⟨z,hz⟩ := den r w
  rw [initial_iff]
  have hh := eq_add_of_sub_eq hy
  have ht := eq_add_of_sub_eq hx
  unfold Echo at g
  have cop : IsCoprime r (1+r*(2+4*r)) := ⟨-(2+4*r),1,by ring⟩
  refine cop.pow_left.dvd_of_dvd_mul_left ?_
  refine lift_sub g ?_
  simp only [scan, twist, polarity, ↓reduceIte, hz, hh, ht, pow_zero]
  stripTerms

/-- Local parameter times an admissible displacement at the deeper observer. -/
def Flank (r h : R) (c : Bool) : Prop :=
  if c then
    r^3 ∣ h-(1-r+r^2) ∨
    ∃ m, (m = 2 ∨ m = 3 ∨ m = 4) ∧ r^4 ∣ h-(1-r+2*r^2-m*r^3)
  else r^3 ∣ h-1

/-- The corresponding displacement at the shallower observer. -/
def Rim (r h : R) (c : Bool) : Prop :=
  r^3 ∣ h-(1-(if c then 1 else 0)*r^2)

omit [IsDomain R] in
theorem Rim.flat {c : Bool} (a : Rim r h c) : r^2 ∣ h-1 := by
  obtain ⟨x,hx⟩ := a
  exact ⟨r*x-(if c then 1 else 0),by linear_combination hx⟩

omit [IsDomain R] in
theorem Flank.slope {c : Bool} (a : Flank r h c) :
    r^2 ∣ h-(1-(if c then 1 else 0)*r) := by
  cases c
  · simpa using (pow_dvd_pow r (by decide : 2 ≤ 3)).trans (show r^3 ∣ h-1 from a)
  · change r^3 ∣ h-(1-r+r^2) ∨ _ at a
    rcases a with ⟨x,hx⟩ | ⟨m,_,x,hx⟩
    · exact ⟨r*x+1,by simp only [↓reduceIte]; linear_combination hx⟩
    · exact ⟨r^2*x+2-m*r,by simp only [↓reduceIte]; linear_combination hx⟩

theorem Echo.clash {T : Type} [CommRing T] [IsDomain T] {s u k : T} {c : Bool}
    (f : Sharp r) (g : Sharp s)
    (a : Flank r h c) (d : Rim s k c)
    (ink : (r ∣ t ∧ s^2 ∣ u-1) ∨ s ∣ u)
    (x : Echo r (false :: w) false 0 2 t h)
    (y : Echo s (true :: dual w) true 0 0 u k) : False := by
  rcases ink with ⟨i,j⟩ | j
  · have glow := flare j d y
    cases c
    · have fire : Initial s (scan s (dual w)).e 2 1 := by simpa using glow
      obtain ⟨v,hv,_⟩ := twice g g.one (by convert g.two using 2; ring) fire
      rw [← dual_dual w,hv] at x
      exact odd_tail f i a x
    · have fire : Initial s (scan s (dual w)).e 2 2 := by
        convert glow using 1
        simp
        ring
      obtain ⟨v,hv,h₀⟩ := twice g g.two (by convert g.three using 2; ring) fire
      have h₁ : Initial s (scan s v).e 2 1 := by convert h₀ using 1; ring
      obtain ⟨z,rfl,_⟩ := twice g g.one (by convert g.two using 2; ring) h₁
      rw [← dual_dual w,hv] at x
      change r^3 ∣ h-(1-r+r^2) ∨ _ at a
      rcases a with e | ⟨m,hm,e⟩
      · exact even_tail f i e x
      · exact last_tail f i hm e x
  · exact dark g j d.flat y

private theorem tilt (f : Sharp r) (bit : r ∣ t ∨ r ∣ t-1)
    (slope : r^2 ∣ h-(1-r)) (g : Echo r w true 0 0 t h) : False := by
  have digit : ∃ d, (d = 0 ∨ d = 1) ∧ r ∣ t-d := by
    rcases bit with a | a
    · exact ⟨0,.inl rfl,by simpa using a⟩
    · exact ⟨1,.inr rfl,a⟩
  obtain ⟨d,hd,x,hx⟩ := digit
  obtain ⟨y,hy⟩ := slope
  have low : r^2 ∣ (scan r w).e-(1+r*(d-2))*(scan r w).d := by
    refine remove f 2 0 (2-d) _ ?_
    unfold Echo at g
    refine lift_add g ?_
    simp only [polarity, ↓reduceIte, eq_add_of_sub_eq hx, eq_add_of_sub_eq hy, pow_zero]
    stripTerms
  rcases hot_test f _ low with e | e
  · rcases hd with rfl | rfl
    · exact f.two (by convert dvd_neg.mpr e using 1; ring)
    · exact f.negOne (by convert e using 1; ring)
  · rcases hd with rfl | rfl
    · exact f.three (by convert dvd_neg.mpr e using 1; ring)
    · exact f.two (by convert dvd_neg.mpr e using 1; ring)

variable {T : Type} [CommRing T] {s k : T}

/-- A linear term at the shallow observer already bars a return.
With no such term the next two digits must match the deep reading. -/
def Ink (r h : R) (s k : T) : Prop :=
  (∃ c, Flank r h c ∧ Rim s k c) ∨
    ((r^2 ∣ h-1 ∨ r^2 ∣ h-(1-r)) ∧ s^2 ∣ k-(1-s))

omit [IsDomain R] in
theorem Ink.slopes (a : Ink r h s k) :
    (r^2 ∣ h-1 ∨ r^2 ∣ h-(1-r)) ∧ (s^2 ∣ k-1 ∨ s^2 ∣ k-(1-s)) := by
  rcases a with ⟨b,f,d⟩ | ⟨f,d⟩
  · refine ⟨?_,.inl d.flat⟩
    cases b
    · exact .inl (by simpa using f.slope)
    · exact .inr (by simpa using f.slope)
  · exact ⟨f,.inr d⟩

theorem Ink.clash [IsDomain T] {u : T} (f : Sharp r) (g : Sharp s)
    (a : Ink r h s k) (ink : (r ∣ t ∧ s^2 ∣ u-1) ∨ s ∣ u)
    (x : Echo r (false :: w) false 0 2 t h)
    (y : Echo s (true :: dual w) true 0 0 u k) : False := by
  rcases a with ⟨_,l,m⟩ | ⟨_,d⟩
  · exact Echo.clash f g l m ink x y
  · exact tilt g (ink.elim (fun i => .inr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans i.2))
      Or.inl) d y

omit [IsDomain R] in
private theorem outside (f : Sharp r) {x y z : R}
    (a : x = 0 ∨ x = 1) (b : y = 0 ∨ y = 1) (c : z = 0 ∨ z = 1) :
    ¬ r ∣ x-2-y-z := by
  intro e
  rcases a with rfl | rfl
  · rcases b with rfl | rfl
    · rcases c with rfl | rfl
      · exact f.two (by convert dvd_neg.mpr e using 1; ring)
      · exact f.three (by convert dvd_neg.mpr e using 1; ring)
    · rcases c with rfl | rfl
      · exact f.three (by convert dvd_neg.mpr e using 1; ring)
      · exact f.four (by convert dvd_neg.mpr e using 1; ring)
  · rcases b with rfl | rfl
    · rcases c with rfl | rfl
      · exact f.one (by convert dvd_neg.mpr e using 1; ring)
      · exact f.two (by convert dvd_neg.mpr e using 1; ring)
    · rcases c with rfl | rfl
      · exact f.two (by convert dvd_neg.mpr e using 1; ring)
      · exact f.three (by convert dvd_neg.mpr e using 1; ring)

theorem Echo.premature (f : Sharp r)
    (ink : r ∣ t ∨ r ∣ t-1)
    (flat : r^2 ∣ h-1 ∨ r^2 ∣ h-(1-r))
    (g : Echo r (true :: false :: w) true 1 0 t h) : False := by
  have bit : ∃ x, (x = 0 ∨ x = 1) ∧ r ∣ t-x := by
    rcases ink with a | a
    · exact ⟨0,.inl rfl,by simpa using a⟩
    · exact ⟨1,.inr rfl,a⟩
  have ramp : ∃ y, (y = 0 ∨ y = 1) ∧ r^2 ∣ h-(1-y*r) := by
    rcases flat with a | a
    · exact ⟨0,.inl rfl,by simpa using a⟩
    · exact ⟨1,.inr rfl,by simpa using a⟩
  let v := scan r (true :: false :: w)
  have jump : ∃ z, (z = 0 ∨ z = 1) ∧ r^2 ∣ v.e-(1+r*z)*v.d := by
    rcases kick r w with a | a
    · exact ⟨0,.inl rfl,by simpa [v] using a⟩
    · exact ⟨1,.inr rfl,by simpa [v] using a⟩
  obtain ⟨x,hx,u,hu⟩ := bit
  obtain ⟨y,hy,j,hj⟩ := ramp
  obtain ⟨z,hz,k,hk⟩ := jump
  obtain ⟨d,hd⟩ := den r (true :: false :: w)
  have ht := eq_add_of_sub_eq hu
  have hh := eq_add_of_sub_eq hj
  have he := eq_add_of_sub_eq hk
  have h₂ : r^2 ∣ (1+r+r^2)*h*v.d-(1+r*(1-y+d)) := by
    unfold v
    rw [hh,hd]
    stripTerms
  have h₃ : r^2 ∣ (1+r+r^2)^2*summit r-r*h*(t+r^2)-(1+r*(3-x)) := by
    rw [hh,ht]
    unfold summit
    stripTerms
  have h₄ : r^2 ∣ v.e-(1+r*(z+d)) := by
    rw [he]
    unfold v
    rw [hd]
    stripTerms
  obtain ⟨i,hi⟩ := h₂
  obtain ⟨a,ha⟩ := h₃
  obtain ⟨b,hb⟩ := h₄
  have eq : r^2*i+(1+r*(1-y+d))-(r^2*a+(1+r*(3-x)))*(r^2*b+(1+r*(z+d))) = 0 := by
    rw [← eq_add_of_sub_eq hi, ← eq_add_of_sub_eq ha, ← eq_add_of_sub_eq hb]
    unfold v
    simp only [Echo, polarity, ↓reduceIte, pow_zero, pow_one] at g
    linear_combination g
  refine f.reject 1 _ (outside f hx hy hz) eq ?_
  stripTerms

end MatrixMortality.Crossed
