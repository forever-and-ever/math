import MatrixMortality.ClockLast

/-!
# Forced blocks on the second pass

The displacement stays large through premature changes of bit. The
only change pointing into the real image forces more alternating pairs
than are possible at the opposite observer.
-/

namespace MatrixMortality.Crossed.Return

open Place Jet

variable {t h : ℚ} {b : Bool} {n i j : ℕ} {w : List Bool}

private theorem floor_at (a : Return t h b n i j w) (m k v : ℕ) {c : ℚ}
    (small : c*(21/20) < tri rate^2*(span rate^m/rate^k)) (hn : m ≤ n) (hv : v ≤ k+3*(n-m)) :
    c < tri rate^2*span rate^n/(rate^v*h) := by
  have lo := mul_le_mul_of_nonneg_left (above m k hn hv) (sq_nonneg (tri rate))
  rw [← mul_div_assoc _ (span rate^n)] at lo
  have hr := rate_pos
  have hs : 0 < span rate := by norm_num [span, tri, rate]
  have hh := a.mark.range.1
  rw [div_mul_eq_div_div]
  exact ((lt_div_iff₀ (by norm_num : (0 : ℚ) < 21/20)).mpr (small.trans_le lo)).trans_le
    (div_le_div_of_nonneg_left (by positivity) hh a.mark.range.2)

private theorem close (a : Return t h b n i j w) (hn : 1 ≤ n) (small : i = 2 ∨ j = 2) :
    4/5 < orbit rate w ∧ orbit rate w < 6/5 := by
  have hs := a.sum
  have hi : i+1 ≤ 4+3*(n-1) := by omega
  have lo := a.floor_at 1 4 (i+1) (c := 35) (by norm_num [tri, span, rate]) hn hi
  have ht := a.range
  refine nearby a.hit ?_
  cases b
  · left
    simp only [address, polarity, Bool.false_eq_true, ↓reduceIte, one_mul]
    linarith
  · right
    simp only [address, polarity, ↓reduceIte, one_mul, neg_mul, neg_div]
    linarith

private theorem stop_left (a : Return t h false (n+1) i 0 (false :: true :: w)) : False := by
  have hs := a.sum
  have lo := a.floor_at 1 6 (i+1) (c := 9) (by norm_num [tri, span, rate]) (by omega) (by omega)
  have ht := a.range
  refine a.hit.low_gate ?_
  simp only [address, polarity, Bool.false_eq_true, ↓reduceIte, one_mul]
  linarith

private theorem stop_right (a : Return t h true n 0 j (true :: false :: w)) (hn : 2 ≤ n)
    (e : Initial west.key (scan west.key (dual (true :: false :: w))).e j
      (-polarity (!true))) : False := by
  have hs := a.sum
  have lo := a.floor_at 2 8 j (c := 6*tri rate) (by norm_num [tri, span, rate]) hn (by omega)
  have hr := rate_pos
  have jump : 6*tri rate*rate^j < tri rate^2*span rate^n/h := by
    rw [div_mul_eq_div_div,div_right_comm] at lo
    exact (lt_div_iff₀ (by positivity)).mp lo
  have eq : 1/orbit rate w = (tri rate^2*span rate^n/h-rate*(t+rate^2))/tri rate := by
    refine Reads.recoil ?_
    have hit := a.hit
    rw [address, pow_one, div_mul_eq_div_div, div_right_comm, mul_assoc, mul_div_assoc] at hit
    exact hit
  have ht := a.range
  have limit : 6*rate^j-13/4 < 1/orbit rate w := by
    rw [eq,lt_div_iff₀ (by norm_num [tri, rate])]
    norm_num [tri, rate] at jump ⊢
    linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have adjusted : 39/4*rate^k-13/4 < 1/orbit rate w := by
    have hk : 0 < rate^k := pow_pos hr _
    rw [pow_succ] at limit
    unfold rate at limit hk ⊢
    linarith
  obtain ⟨z,rfl⟩ := force_volley adjusted
  have swap (k : ℕ) : dual (volley false k z) = volley true k (dual z) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change true :: false :: dual (volley false k z) = _
      rw [ih]
      rfl
  change Initial _ (scan _ (false :: true :: dual _)).e _ _ at e
  rw [swap] at e
  exact Nat.not_succ_le_self (k+1) (e.lower west.sharp (plunge _ _ _) (west.sharp.sign _))

section

variable {R T : Type} [CommRing R] [CommRing T] [IsDomain R] [IsDomain T]
  {r : R} {s : T} {c : Bool}

private theorem run (f : Sharp r) (g : Sharp s)
    (a : Initial r (scan r (false :: false :: w)).e i (-polarity b))
    (d : Initial s (scan s (true :: true :: dual w)).e j (-polarity c))
    (sum : i+j = 3*(n+1)+2)
    (limit : i = 2 → ∀ z, w ≠ false :: false :: false :: false :: false :: false :: z) :
    2 ≤ i ∧ 1 ≤ j ∧ ∃ z, w = true :: z := by
  refine ⟨a.lower f (narrow _ _) (f.sign _),?_⟩
  match w with
  | true :: z =>
    have h : s ∣ (scan s (true :: true :: dual (true :: z))).e := by
      change s ∣ (scan s (true :: true :: false :: dual z)).e
      simp only [scan, twist, fall]
      stripTerms
    exact ⟨d.lower g (by simpa using h : s^1 ∣ _) (g.sign _),z,rfl⟩
  | [] =>
    have hi := (a.low f (pair _)).1
    exact False.elim (double_tip g ((pow_dvd_pow s (show 3 ≤ j by omega)).trans d.dvd))
  | false :: z =>
    have hi := (a.low f (triple _ z)).1
    obtain ⟨p,hp⟩ := eight (w := dual z) g
      ((pow_dvd_pow s (show 3 ≤ j by omega)).trans d.dvd)
    exact False.elim (limit hi (dual p) (by rw [← dual_dual z,hp]; rfl))

end

theorem peel (a : Return t h b (n+1) i j w) (d : Dye (n+1) i j t) :
    (2 ≤ i ∧ 1 ≤ j ∧ ∃ z, w = false :: false :: true :: z) ∨
    (1 ≤ i ∧ 2 ≤ j ∧ ∃ z, w = true :: true :: false :: z) := by
  obtain ⟨p,q⟩ := d.clear
  obtain ⟨l,r⟩ := a.first p q
  have hs := a.sum
  match w with
  | [] => exact False.elim (a.hit.finite rate_pos rfl)
  | [false] =>
    have hi := (l.low east.sharp (lone _)).1
    have hj := (r.high west.sharp (other _)).1
    omega
  | [true] =>
    have hi := (l.high east.sharp (other _)).1
    have hj := (r.low west.sharp (lone _)).1
    omega
  | false :: true :: w =>
    obtain ⟨rfl,hb⟩ := r.high west.sharp (opposite _ (dual w))
    cases b
    · exact False.elim a.stop_left
    · contradiction
  | true :: false :: w =>
    obtain ⟨rfl,rfl⟩ := l.high east.sharp (opposite _ w)
    cases n
    · exact False.elim (a.premature d)
    · exact False.elim (a.stop_right (by omega) r)
  | false :: false :: w =>
    obtain ⟨hi,hj,z,rfl⟩ := run east.sharp west.sharp l r hs (by
      intro e z hz
      subst w
      exact lt_asymm (a.close (by omega) (.inl e)).1 (eight_left z))
    exact .inl ⟨hi,hj,z,rfl⟩
  | true :: true :: w =>
    have l' : Initial east.key (scan east.key (true :: true :: dual (dual w))).e i
        (-polarity b) := by rw [dual_dual]; exact l
    obtain ⟨hj,hi,z,hz⟩ := run (w := dual w) west.sharp east.sharp r l'
      ((Nat.add_comm j i).trans hs) (by
        intro e z hz
        have lim := a.close (by omega) (.inr e)
        rw [← dual_dual w,hz] at lim
        exact lt_asymm lim.2 (eight_right (dual z)))
    exact .inr ⟨hi,hj,dual z,by rw [← dual_dual w,hz]; rfl⟩

private theorem strip_ash
    (a : Return t h b (n+1) (i+2) (j+1) (false :: false :: true :: w)) :
    Return (ash t) h (!b) n i j w := by
  refine ⟨?_,a.mark,by have hs := a.sum; omega,?_⟩
  · have ht := a.range
    norm_num [ash, span, tri, rate]
    constructor <;> linarith
  · have hh := a.mark.range.1
    have hs : 0 < span rate := by norm_num [span, tri, rate]
    have hr := rate_pos
    convert ash_iff.mp a.hit using 1
    rw [address,address,ash,ash,flip,pow_succ (span rate)]
    field_simp
    ring

private theorem strip_birch
    (a : Return t h b (n+1) (i+1) (j+2) (true :: true :: false :: w)) :
    Return (birch t) h (!b) n i j w := by
  refine ⟨?_,a.mark,by have hs := a.sum; omega,?_⟩
  · have ht := a.range
    norm_num [birch, span, tri, rate]
    constructor <;> linarith
  · have hh := a.mark.range.1
    have hs : 0 < span rate := by norm_num [span, tri, rate]
    have hr := rate_pos
    convert birch_iff.mp a.hit using 1
    rw [address,address,birch,birch,flip,pow_succ (span rate)]
    field_simp
    ring

theorem impossible (a : Return t h b n i j w) (d : Dye n i j t) : False := by
  induction n generalizing t b i j w with
  | zero => exact a.terminal d
  | succ n ih =>
    rcases a.peel d with ⟨hi,hj,z,rfl⟩ | ⟨hi,hj,z,rfl⟩
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact ih a.strip_ash (.inl d.ash)
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hj
      exact ih a.strip_birch (.inl d.birch)

end MatrixMortality.Crossed.Return
