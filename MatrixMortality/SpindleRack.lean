import MatrixMortality.SpindleSeam

/-! # Reading and removing two depths -/

namespace MatrixMortality.Spindle

/-- One address, indexed by its depths at 2 and at 3. -/
def address (i j : ℕ) (t : ℚ) := u^i*d^j*t

/-- A head with a second representation for the crossing case. -/
structure Loaded (t : ℚ) : Prop extends Head t where
  backup : ∃ s, Head s ∧ t = bridge s

variable {o : Seed}

variable {t x : ℚ} {i j : ℕ}

theorem tick_address (i j : ℕ) (t : ℚ) :
    address (i+1) (j+1) t = tick (address i j t) := by
  unfold address tick v
  rw [pow_succ, pow_succ]
  ring

theorem latch_address (i j : ℕ) (t : ℚ) :
    address (i+2) (j+3) t = q*address i j t := by
  unfold address q
  rw [pow_add, pow_add]
  ring

theorem start_address (t : ℚ) : address 0 0 t = t := by simp [address]

namespace Head

theorem two (h : Head t) (i j : ℕ) :
    Eye.two.size (address i j t) = Eye.two.size v^i := by
  rw [address, Eye.mul, Eye.mul, Eye.pow, Eye.pow, Eye.size_v,
    Eye.size_u, Eye.size_d, h.bright]
  simp

theorem three (h : Head t) (i j : ℕ) :
    Eye.three.size (address i j t) = Eye.three.size v^j := by
  rw [address, Eye.mul, Eye.mul, Eye.pow, Eye.pow, Eye.size_v,
    Eye.size_u, Eye.size_d, h.bright]
  simp

theorem size (h : Head t) {a b : ℕ} (hi : a ≤ i) (hj : b ≤ j) :
    |address i j t| ≤ u^a*|d|^b*(100001/100000) := by
  have hu : 0 < u := by norm_num [u]
  have hd : |d| < 1 := by norm_num [d]
  have hu₀ := pow_le_pow_of_le_one hu.le (show u ≤ 1 by norm_num [u]) hi
  have hd₀ := pow_le_pow_of_le_one (abs_nonneg d) hd.le hj
  rw [address, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos h.pos, abs_of_pos hu]
  exact mul_le_mul (mul_le_mul hu₀ hd₀ (by positivity) (by positivity)) h.hi h.pos.le
    (by positivity)

private theorem band (h : Head t) (i j : ℕ) :
    i = 0 ∧ j = 0 ∨ i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 1 ∨
    -1/500 ≤ address i j t ∧ address i j t ≤ 21/100 := by
  match j with
  | 0 =>
    cases i with
    | zero => exact .inl ⟨rfl,rfl⟩
    | succ i =>
      refine .inr (.inr (.inr ?_))
      have bound := (le_abs_self _).trans (h.size (Nat.succ_pos i) (le_refl 0))
      have pos : 0 < address (i+1) 0 t := by
        have hu : 0 < u := by norm_num [u]
        have ht := h.pos
        unfold address
        rw [pow_zero]
        positivity
      exact ⟨by linarith only [pos], bound.trans (by norm_num [u])⟩
  | 1 =>
    match i with
    | 0 => exact .inr (.inl ⟨rfl,rfl⟩)
    | 1 => exact .inr (.inr (.inl ⟨rfl,rfl⟩))
    | i+2 =>
      have lim : |address (i+2) 1 t| ≤ 1/500 :=
        (h.size (show 2 ≤ i+2 by omega) (le_refl 1)).trans (by norm_num [u, d])
      obtain ⟨l,r⟩ := abs_le.mp lim
      exact .inr (.inr (.inr ⟨by linarith only [l], by linarith only [r]⟩))
  | j+2 =>
    have lim : |address i (j+2) t| ≤ 1/500 :=
      (h.size (Nat.zero_le i) (show 2 ≤ j+2 by omega)).trans (by norm_num [u, d])
    obtain ⟨l,r⟩ := abs_le.mp lim
    exact .inr (.inr (.inr ⟨by linarith only [l], by linarith only [r]⟩))

theorem small (h : Head t) (hi : 1 ≤ i) (hj : 1 ≤ j) :
    address i j t ≤ 1/500 := by
  by_cases h' : j = 1
  · have hu : 0 < u := by norm_num [u]
    have hd : d < 0 := by norm_num [d]
    have neg := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hu i) hd) h.pos
    rw [h', address, pow_one]
    exact neg.le.trans (by norm_num)
  · exact (le_abs_self _).trans ((h.size hi (show 2 ≤ j by omega)).trans
      (by norm_num [u,d]))

theorem live (h : Head t) (i j : ℕ) : address i j t ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero i (by norm_num [u]))
    (pow_ne_zero j (by norm_num [d]))) h.pos.ne'

end Head

namespace Loaded

theorem pop_hook (h : Loaded t) (w : Hit o x) (eq : hook x = q*address i j t) :
    Hit o (address i j t) := by
  rcases h.toHead.band i j with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨lo,hi⟩
  · rw [start_address]
    exact h.toHead.single (by simpa only [eq, start_address] using w.hook)
  · exact False.elim (h.toHead.left w (by simpa [address] using eq))
  · obtain ⟨s,hs,rfl⟩ := h.backup
    rw [tick_address, start_address]
    have key : hook x = hook (tick (tick (q*s))) := by
      calc
        hook x = q*tick (bridge s) := by simpa only [tick_address, start_address] using eq
        _ = hook (tick (drift (tick (bridge s)))) :=
          (latch h.toHead.inside.tick).symm
        _ = hook (tick (hook (tick (drift (tick s))))) := rfl
        _ = hook (tick (tick (q*s))) := by
          rw [latch hs.inside.tick, show q*tick s = tick (q*s) by unfold tick; ring]
    have val := hook_inj w.inside hs.inside.latch.tick.tick key
    exact (hs.seam (val ▸ w)).tick
  · have inside : Inside (address i j t) := by
      unfold Inside
      constructor <;> linarith only [lo,hi]
    have key := hook_inj w.inside inside.drift.tick (eq.trans (latch inside).symm)
    exact cut_band (key ▸ w) lo hi

private theorem support (h : Loaded t) (w : Hit o (address i j t)) :
    i = 0 ∧ j = 0 ∨ 1 ≤ i ∧ 1 ≤ j := by
  have n₂ := h.toHead.two i j
  have n₃ := h.toHead.three i j
  rcases w.colour with ⟨small,_⟩ | ⟨high,_⟩
  · right
    constructor
    · by_contra! bad
      have eq : i = 0 := by omega
      have lt := (small .two).trans_lt (Eye.v_lt _)
      exact lt.ne (by rw [n₂, eq, pow_zero])
    · by_contra! bad
      have eq : j = 0 := by omega
      have lt := (small .three).trans_lt (Eye.v_lt _)
      exact lt.ne (by rw [n₃, eq, pow_zero])
  · left
    constructor
    · by_contra bad
      exact (pow_lt_one₀ Eye.two.v_pos.le Eye.two.v_lt bad).ne (n₂.symm.trans (high _))
    · by_contra bad
      exact (pow_lt_one₀ Eye.three.v_pos.le Eye.three.v_lt bad).ne (n₃.symm.trans (high _))

private theorem cost (h : Loaded t) (w : Hit o x) (eq : address i j t = hook x) :
    2 ≤ i ∧ 3 ≤ j := by
  have n₂ := eq ▸ h.toHead.two i j
  have n₃ := eq ▸ h.toHead.three i j
  rcases w.hook_depth with high | low
  · have h₂ := n₂.symm.trans_le (high .two)
    have h₃ := n₃.symm.trans_le (high .three)
    exact ⟨(pow_le_pow_iff_right_of_lt_one₀ Eye.two.v_pos Eye.two.v_lt).mp
      (h₂.trans_eq Eye.two.size_q), (pow_le_pow_iff_right_of_lt_one₀
        Eye.three.v_pos Eye.three.v_lt).mp (h₃.trans_eq Eye.three.size_q)⟩
  · have e₂ : i = 1 := (pow_right_injective₀ Eye.two.v_pos Eye.two.v_lt.ne)
      ((n₂.symm.trans (low .two)).trans (pow_one _).symm)
    have e₃ : j = 1 := (pow_right_injective₀ Eye.three.v_pos Eye.three.v_lt.ne)
      ((n₃.symm.trans (low .three)).trans (pow_one _).symm)
    have bad : hook x < -1/50000 := by
      rw [← eq, e₂, e₃, tick_address, start_address]
      exact h.toHead.negative
    have lim := drift_mono (by norm_num [Inside]) w.inside.turn.tick w.inside.turn.tick.1
    have l : -1/50000 ≤ drift (-1/125) := by norm_num [drift, turn, a, c]
    exact False.elim (bad.not_ge (l.trans lim))

end Loaded

/-- The admissible cone of the two depths. -/
def Fits (i j : ℕ) := i ≤ j ∧ 2*j ≤ 3*i

/-- The reading can stop before the turn precisely at the source. -/
def Stops (o : Seed) (i j : ℕ) (t : ℚ) : Prop :=
  ∃ k l m n, o.point = address k l t ∧ i = k+m ∧ j = l+n ∧ Fits m n

private theorem read (h : Loaded t) (w : Hit o (address i j t)) :
    (Fits i j ∧ Hit o t) ∨ Stops o i j t := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    rcases h.support w with ⟨rfl,rfl⟩ | ⟨hi,hj⟩
    · exact .inl ⟨⟨le_rfl,by decide⟩, (start_address t) ▸ w⟩
    by_cases e : address i j t = o.point
    · exact .inr ⟨i,j,0,0,e.symm,rfl,rfl,le_rfl,by decide⟩
    rcases low_prefix w e (h.toHead.small hi hj) with ⟨x,hx,eq⟩ | ⟨x,hx,eq⟩
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hj
      have key := tick_inj ((tick_address a b t).symm.trans eq)
      rcases ih a (by omega) (j := b) (key.symm ▸ hx) with
        ⟨⟨l,r⟩,hit⟩ | ⟨k,l,m,n,h₁,h₂,h₃,hu,hv⟩
      · exact .inl ⟨⟨by omega,by omega⟩,hit⟩
      · exact .inr ⟨k,l,m+1,n+1,h₁,by omega,by omega,by omega,by omega⟩
    · obtain ⟨l,r⟩ := h.cost hx eq
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' l
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' r
      have tail := h.pop_hook hx (eq.symm.trans (latch_address a b t))
      rcases ih a (by omega) tail with ⟨⟨l',r'⟩,hit⟩ | ⟨k,l',m,n,h₁,h₂,h₃,hu,hv⟩
      · exact .inl ⟨⟨by omega,by omega⟩,hit⟩
      · exact .inr ⟨k,l',m+2,n+3,h₁,by omega,by omega,by omega,by omega⟩

theorem Fits.write (fit : Fits i j) (w : Hit o t) : Hit o (address i j t) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    obtain ⟨l,r⟩ := fit
    by_cases e : i = j
    · subst j
      cases i with
      | zero => exact (start_address t).symm ▸ w
      | succ a =>
        rw [tick_address]
        exact (ih a (by omega) ⟨le_rfl,by omega⟩).tick
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ j by omega)
      rw [latch_address]
      exact (ih a (by omega) ⟨by omega,by omega⟩).latch

theorem Stops.write (h : Stops o i j t) : Hit o (address i j t) := by
  obtain ⟨k,l,m,n,eq,rfl,rfl,fit⟩ := h
  have link : address (k+m) (l+n) t = address m n o.point := by
    rw [eq]
    unfold address
    rw [pow_add, pow_add]
    ring
  rw [link]
  exact fit.write .start

/-- Strip both depths, with an early stop possible only at the actual source. -/
theorem decode_from (h : Loaded t) (i j : ℕ) :
    Hit o (address i j t) ↔ (Fits i j ∧ Hit o t) ∨ Stops o i j t :=
  ⟨read h, fun w => w.elim (fun ⟨f,g⟩ => f.write g) Stops.write⟩

/-- At the origin every address has to be read in full. -/
theorem decode (h : Loaded t) (i j : ℕ) :
    Hit origin (address i j t) ↔ Fits i j ∧ Hit origin t := by
  rw [decode_from h]
  refine or_iff_left ?_
  rintro ⟨k,l,_,_,z,_⟩
  exact h.toHead.live k l z.symm

end MatrixMortality.Spindle
