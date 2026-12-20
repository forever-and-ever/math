import MatrixMortality.ClockJet

/-!
# Counting local depth

At a finite address the two observers have complementary signs. Each
computes a depth from the column of the very same word.
-/

namespace MatrixMortality.Crossed

variable {R : Type} [CommRing R] {r t : R} {w : List Bool} {n u : ℕ} {b : Bool}

/-- False for a positive displacement, true for a negative one. -/
def polarity (b : Bool) : R := if b then -1 else 1

theorem flip (b : Bool) : polarity (!b) = -polarity (R := R) b := by
  cases b <;> simp [polarity]

theorem Sharp.sign (h : Sharp r) (b : Bool) : ¬ r ∣ -polarity b := by
  cases b
  · exact h.negOne
  · simpa [polarity] using h.one

/-- The four-term sum over the local ring. -/
def summit (r : R) := 1+r+r^2+r^3

/-- The cleared equation in the local column. -/
def Signal (r : R) (w : List Bool) (b : Bool) (n u : ℕ) (t : R) : Prop :=
  r^u * ((1+r+r^2)*(Jet.scan r w).d) =
    -r*((polarity b*summit r^n+r^u*(t+r^2))*(Jet.scan r w).e)

private theorem crest (r : R) (w : List Bool) :
    ∃ c, (1+r+r^2)*(Jet.scan r w).d = 1+r*c := by
  obtain ⟨z,hz⟩ := Jet.den r w
  exact ⟨1+r+(1+r+r^2)*z, by rw [hz]; ring⟩

theorem ridge (r : R) (n : ℕ) : ∃ c, summit r^n = 1+r*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨1+r+r^2+c*summit r,by rw [pow_succ,hc]; unfold summit; ring⟩

theorem Signal.pos (h : Signal r w b n u t) (f : Sharp r) : 0 < u := by
  obtain ⟨c,hc⟩ := crest r w
  by_contra! h₀
  have eq := h
  rw [Signal, Nat.eq_zero_of_le_zero h₀, pow_zero, one_mul, hc] at eq
  exact f.one ⟨-((polarity b*summit r^n+1*(t+r^2))*(Jet.scan r w).e)-c,
    by linear_combination eq⟩

theorem Signal.shift [IsDomain R] (h : Signal r w b n (u+1) t) (f : Sharp r) :
    r^u * ((1+r+r^2)*(Jet.scan r w).d) +
      (polarity b*summit r^n+r^(u+1)*(t+r^2))*(Jet.scan r w).e = 0 := by
  refine mul_left_cancel₀ f.nz ?_
  have eq := h
  rw [Signal,pow_succ] at eq
  rw [pow_succ]
  linear_combination eq

theorem Sharp.leading [IsDomain R] (f : Sharp r) {k : ℕ} {a z x : R}
    (h : r^k*(1+r*a)+(polarity b+r*z)*x = 0) :
    Initial r x k (-polarity b) := by
  let s := polarity (R := R) b
  have hs : s*s = 1 := by cases b <;> simp [s, polarity]
  have eq : r^k*(1+r*a)+(s+r*z)*x = 0 := h
  have cop : IsCoprime r (s+r*z) :=
    ⟨-s*z, s, by linear_combination hs⟩
  have dvd : r^k ∣ x := cop.pow_left.dvd_of_dvd_mul_left
    ⟨-(1+r*a), by linear_combination eq⟩
  obtain ⟨y,hx⟩ := dvd
  have key : 1+r*a+(s+r*z)*y = 0 := by
    refine mul_left_cancel₀ (pow_ne_zero k f.nz) ?_
    rw [hx] at eq
    linear_combination eq
  refine ⟨-s*(a+z*y), ?_⟩
  rw [hx]
  change r^k*y = r^k*(-s+r*(-s*(a+z*y)))
  linear_combination r^k*s*key - r^k*y*hs

theorem Initial.high [IsDomain R] {x : R} (h : Initial r x u (-polarity b)) (f : Sharp r)
    (d : Initial r x 0 1) : u = 0 ∧ b = true := by
  obtain ⟨hu,hs⟩ := h.unique f d (f.sign _) f.one
  refine ⟨hu, ?_⟩
  cases b
  · exact False.elim (f.two (by convert dvd_neg.mpr hs using 1; unfold polarity; simp; ring))
  · rfl

theorem Initial.low [IsDomain R] {x : R} (h : Initial r x u (-polarity b)) (f : Sharp r)
    (d : Initial r x 2 (-1)) : u = 2 ∧ b = false := by
  obtain ⟨hu,hs⟩ := h.unique f d (f.sign _) f.negOne
  refine ⟨hu, ?_⟩
  cases b
  · rfl
  · exact False.elim (f.two (by convert hs using 1; unfold polarity; simp; ring))

theorem Signal.first [IsDomain R] (h : Signal r w b n u t) (f : Sharp r) :
    Initial r (Jet.scan r w).e (u-1) (-polarity b) := by
  obtain _ | k := u
  · exact False.elim (Nat.lt_irrefl 0 (h.pos f))
  obtain ⟨a,ha⟩ := crest r w
  obtain ⟨c,hc⟩ := ridge r n
  let s := polarity (R := R) b
  let z := s*c+r^k*(t+r^2)
  have eq : r^k*(1+r*a)+(s+r*z)*(Jet.scan r w).e = 0 := by
    have e := h.shift f
    rw [ha, hc, pow_succ] at e
    unfold z s
    linear_combination e
  simpa using f.leading (b := b) (z := z) eq

theorem Signal.high [IsDomain R] (h : Signal r w b n u t) (f : Sharp r)
    (d : Initial r (Jet.scan r w).e 0 1) : u = 1 ∧ b = true := by
  obtain ⟨hu,hb⟩ := (h.first f).high f d
  have hp := h.pos f
  exact ⟨by omega,hb⟩

theorem Signal.low [IsDomain R] (h : Signal r w b n u t) (f : Sharp r)
    (d : Initial r (Jet.scan r w).e 2 (-1)) : u = 3 ∧ b = false := by
  obtain ⟨hu,hb⟩ := (h.first f).low f d
  exact ⟨by omega,hb⟩

variable [IsDomain R]

open scoped Jet

theorem Sharp.reject {p : R} (f : Sharp r) (k : ℕ) (a : R) (b₀ : ¬ r ∣ a)
    (eq : p = 0) (d : r^(k+1) ∣ p-r^k*a) : False := by
  have init := initial_iff.mpr d
  rw [eq] at init
  exact absurd (init.lower f (dvd_zero (r^(k+1))) b₀) (Nat.not_succ_le_self _)

/-- A run stopping at depth three cannot have two more reset letters. -/
theorem Signal.bounce (h : Signal r (false :: false :: w) false 2 3 t)
    (f : Sharp r) (g : r^2 ∣ (Jet.scan r w).e) : False := by
  obtain ⟨d,hd⟩ := Jet.den r (false :: false :: w)
  obtain ⟨a,ha⟩ := Jet.rebound g
  have he := eq_add_of_sub_eq ha
  refine f.reject 3 1 f.one (h.shift f) ?_
  simp only [he, hd, summit, polarity, Bool.false_eq_true, ↓reduceIte]
  stripTerms

omit [IsDomain R] in
private theorem incline (r : R) (n : ℕ) :
    ∃ c, summit r^n = 1+(n : R)*r+r^2*c := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*summit r+(n : R)*(1+r+r^2)+1+r,?_⟩
    rw [pow_succ, hu, Nat.cast_succ]
    unfold summit
    ring

private theorem kick_test (f : Sharp r) (h : Signal r (true :: false :: w) true n 1 t)
    (c : R) (hc : r^2 ∣
      (Jet.scan r (true :: false :: w)).e-(1+r*c)*(Jet.scan r (true :: false :: w)).d) :
    r ∣ t+1-(n : R)-c := by
  by_contra no
  obtain ⟨d,hd⟩ := Jet.den r (true :: false :: w)
  obtain ⟨a,ha⟩ := hc
  have he := eq_add_of_sub_eq ha
  refine f.reject 1 _ no (h.shift f) ?_
  obtain ⟨z,hz⟩ := incline r n
  simp only [polarity, ↓reduceIte, he, hd, hz]
  stripTerms

private theorem kick_cases (f : Sharp r) (h : Signal r (true :: false :: w) true n 1 t) :
    r ∣ t+1-(n : R) ∨ r ∣ t+1-(n : R)-1 := by
  rcases Jet.kick r w with h₀ | h₁
  · left
    simpa using kick_test f h 0 (by simpa using h₀)
  · right
    exact kick_test f h 1 (by simpa using h₁)

theorem Signal.third (h : Signal r (true :: false :: w) true 3 1 t)
    (f : Sharp r) (fit : r ∣ t ∨ r^2 ∣ t-1) : False := by
  rcases fit with ⟨u,hu⟩ | ⟨u,hu⟩
  · rcases kick_cases f h with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact f.two ⟨u-v,by linear_combination hu - hv⟩
    · exact f.three ⟨u-v,by linear_combination hu - hv⟩
  · rcases kick_cases f h with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact f.one ⟨r*u-v,by linear_combination hu - hv⟩
    · exact f.two ⟨r*u-v,by linear_combination hu - hv⟩

private theorem bias (h : Signal r (true :: false :: w) true 2 1 t)
    (f : Sharp r) (fit : r ∣ t ∨ r^2 ∣ t-1) : r^2 ∣ t-1 := by
  refine fit.resolve_left ?_
  rintro ⟨u,hu⟩
  rcases kick_cases f h with ⟨v,hv⟩ | ⟨v,hv⟩
  · exact f.one ⟨u-v,by linear_combination hu - hv⟩
  · exact f.two ⟨u-v,by linear_combination hu - hv⟩

theorem Signal.second
    (h : Signal r (true :: false :: false :: true :: false :: true :: w) true 2 1 t)
    (f : Sharp r) (fit : r ∣ t ∨ r^2 ∣ t-1) : False := by
  obtain ⟨u,hu⟩ := bias h f fit
  obtain ⟨d,hd⟩ := Jet.den r (true :: false :: false :: true :: false :: true :: w)
  obtain ⟨a,ha⟩ := Jet.recoil r w
  have he := eq_add_of_sub_eq ha
  have ht := eq_add_of_sub_eq hu
  refine f.reject 2 (-1) f.negOne (h.shift f) ?_
  simp only [he, hd, ht, summit, polarity, ↓reduceIte]
  stripTerms

end MatrixMortality.Crossed
