import MatrixMortality.FuseClock

/-! # Reading every gap, including a possible early exit -/

namespace MatrixMortality.Fuse

variable {r : Source} {a b : Slot} {x s : ℚ} {n : ℕ} {w : List ℕ}

/-- Remaining point after the long run and its compulsory guard. -/
def rest (s e : ℚ) := fee (court s e) - 4

private theorem shift_back {k : ℕ} (hk : 32 ≤ k) (y : ℚ) :
    (k : ℚ)+y = ((k-32 : ℕ) : ℚ)+(y+32) := by
  rw [Nat.cast_sub hk]
  push_cast
  ring

private theorem end_charge (h : Bias s) (hv : value r w = leak a 0 s) :
    Armed a.shift ∧ ∃ z, w = a.gap :: 4 :: z ∧ value r z = rest s a.shift := by
  obtain ⟨_,_,e⟩ := timeout a h
  have miss : leak a 0 s ≠ r.point := by
    have t : (10000 : ℚ) ≤ a.gap := by exact_mod_cast a.tall
    intro he
    rw [he] at e
    rcases a.mode with p | p
    · linarith only [t,e,r.bound,(p.court h).2.1]
    · linarith only [t,e,r.bound,(p.court h).2.1]
  rcases a.mode with ha | hs
  · obtain ⟨hd,l,upr⟩ := ha.court h
    obtain ⟨i,u,j,v,rfl,hk,_,b,q⟩ := invoice hv miss e hd
    obtain ⟨rfl,rfl⟩ := b.exit l upr
    have hu : u = a.gap := by omega
    obtain ⟨z,v',p⟩ := q (by push_cast; linarith only [l])
    exact ⟨ha,z,by rw [hu,v'],by unfold rest; norm_num at p; linarith only [p]⟩
  · obtain ⟨hd,l,upr⟩ := hs.court h
    have tall := a.tall
    obtain ⟨_,_,_,_,_,_,_,b,_⟩ :=
      invoice hv miss (e.trans (shift_back (by omega) _)) hd
    exact False.elim (b.shut l upr)

/-- Exactly when the timer has expired, a long run can expose the next reading. -/
theorem timeout_iff (a : Slot) (h : Bias s) :
    value r w = target a 0 s ↔
      Armed a.shift ∧ ∃ z, w = 211 :: a.gap :: 4 :: z ∧ value r z = rest s a.shift := by
  obtain ⟨lo,hi,_,k,hk,hd⟩ := fuse a h
  have e : fee (target a 0 s) = (↑(211 : ℕ) : ℚ) + leak a 0 s := by
    simpa using target_fee a 0 h
  constructor
  · intro hv
    obtain ⟨i,u,j,v,rfl,q,y,b,_⟩ :=
      invoice hv (target_miss a 0 h r) e hd
    obtain rfl := b.pulse lo hi hk (by omega)
    have hu : u = 211 := by omega
    have ev : value r v = leak a 0 s := by simpa using y
    obtain ⟨ha,z',rfl,hz⟩ := end_charge h ev
    exact ⟨ha,z',by rw [hu],hz⟩
  · rintro ⟨ha,z,rfl,hz⟩
    have hc : court s a.shift ≠ 0 :=
      ne_of_gt (lt_trans (by norm_num) (ha.court h).2.1)
    rw [digit (target_ne a _ h), e, add_right_inj, eq_comm, digit lo.ne',
      (timeout a h).2.2, add_right_inj, eq_comm, digit hc, hz, rest]
    push_cast
    ring

private theorem no_early (h : Bias s) (t : b.load = 16641*a.load)
    (hv : value r w = fee (target a 0 (single s)+128)-1) : False := by
  have e := early_fee h t
  have tall : (10000 : ℚ) ≤ b.gap := by exact_mod_cast b.tall
  rcases b.mode with ha | hs
  · obtain ⟨hd,l,upr⟩ := ha.flank h
    have hx : fee (target a 0 (single s)+128)-1 ≠ r.point := by
      intro he
      rw [he] at e
      linarith only [tall,l,e,r.bound]
    obtain ⟨_,_,_,_,_,_,_,z,_⟩ := invoice hv hx e hd
    exact z.early l upr
  · obtain ⟨hd,l,upr⟩ := hs.flank h
    have hx : fee (target a 0 (single s)+128)-1 ≠ r.point := by
      intro he
      rw [he] at e
      linarith only [tall,l,e,r.bound]
    have eq := e.trans (shift_back (le_trans (by decide) b.tall) _)
    obtain ⟨_,_,_,_,_,_,_,z,_⟩ := invoice hv hx eq hd
    exact z.premature l upr

private theorem next_seal (a : Slot) (n : ℕ) (h : Bias s) :
    ∃ d : ℤ, (d = 210 ∨ d = 211) ∧ Seal (target a n s) d ∧
      (n = 0 → d = 211) ∧ (n ≠ 0 → d = 210) := by
  cases n with
  | zero => exact ⟨211,.inr rfl,final_seal a h,fun _ => rfl,by omega⟩
  | succ n => exact ⟨210,.inl rfl,step_seal a n h,by omega,fun _ => rfl⟩

/-- Exactly the two possible first blocks, with the full residual point in each case. -/
theorem clock_cut (h : Bias s) (t : b.load = 16641*a.load)
    (hv : value r w = target a (n+1) s) :
    (∃ u, w = 210 :: u ∧ value r u = target a n (single s)) ∨
    ∃ m z, n = m+1 ∧ w = 82 :: 0 :: z ∧ value r z = target b m (pair s) := by
  have e : fee (target a (n+1) s) = (↑(210 : ℕ) : ℚ)+target a n (single s) := by
    simpa using step_fee a n h
  obtain ⟨d,hd,c,zero,pos⟩ := next_seal a n h.single
  obtain ⟨i,l,j,u,rfl,hl,hu,bill,huz⟩ :=
    invoice hv (target_miss a _ h r) e c
  obtain ⟨lo,hi,_⟩ := target_bounds a n h.single
  rcases bill.clock (by linarith only [lo]) hi hd (by omega) with rfl | ⟨rfl,p⟩
  · have eq : l = 210 := by omega
    exact .inl ⟨u,by rw [eq],by simpa using hu⟩
  · have eq : l = 82 := by omega
    obtain ⟨z,qu,hz⟩ := huz (by push_cast; linarith only [lo])
    have cost : fee (target a n (single s)+128) = j+value r z := by norm_num at hz; exact hz
    cases n with
    | zero =>
      have cj : j = 1 := by omega
      rw [cj, Nat.cast_one] at cost
      exact False.elim (no_early h t (by linarith only [cost] : value r z = _))
    | succ m =>
      have cj : j = 0 := by omega
      rw [cj, Nat.cast_zero, zero_add, pair_step h m t] at cost
      exact .inr ⟨m,z,rfl,by rw [eq,qu,cj],cost.symm⟩

theorem single_step (h : Bias s) (hv : value r w = target a n (single s)) :
    value r (210 :: w) = target a (n+1) s := by
  rw [digit (target_ne a _ h), step_fee a n h, hv]
  norm_num

theorem double_step (h : Bias s) (t : b.load = 16641*a.load)
    (hv : value r w = target b n (pair s)) :
    value r (82 :: 0 :: w) = target a (n+2) s := by
  have p := target_bounds a (n+1) h.single
  have nn : target a (n+1) (single s)+128 ≠ 0 := by linarith only [p.1]
  have eq : value r (0 :: w) = target a (n+1) (single s)+128 := by
    rw [digit nn, pair_step h n t, hv]
    simp
  rw [digit (target_ne a _ h), step_fee a _ h, eq]
  push_cast
  ring

end MatrixMortality.Fuse
