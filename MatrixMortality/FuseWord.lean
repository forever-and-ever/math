import MatrixMortality.FuseStop

/-! # Forcing a prescribed clock word with no extraneous suffix -/

namespace MatrixMortality.Fuse

theorem written (u : List Bool) : Bias (write u 0) := (Trace.zero.write u Bias.zero).1

private theorem snoc (u : List Bool) (x : Bool) (s : ℚ) :
    write (u ++ [x]) s = if x then pair (write u s) else single (write u s) := by
  induction u generalizing s with
  | nil => cases x <;> rfl
  | cons y u ih =>
    cases y with
    | false => exact ih _
    | true => exact ih _

private theorem high (u : List Bool) : 1/2 < single (write u 0) := by
  unfold single
  linarith only [(written u).hi]

private theorem low (u : List Bool) : pair (write u 0) < 1/2 := by
  unfold pair
  linarith only [(written u).hi]

private theorem empty (u : List Bool) (m : u.count true = 0) (h : write u 0 = 0) :
    u = [] := by
  cases u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x =>
    cases x with
    | false =>
      have z : single (write u 0) = 0 := by simpa [snoc] using h
      exact False.elim (by linarith only [z,high u])
    | true => simp at m

/-- Leading pairs fix zero. Their count removes exactly that ambiguity. -/
theorem unique {u v : List Bool} (m : u.count true = v.count true)
    (h : write u 0 = write v 0) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (empty v m.symm h.symm).symm
  | append_singleton u x ih =>
    cases v using List.reverseRecOn with
    | nil => exact empty _ m h
    | append_singleton v y =>
      cases x <;> cases y <;> simp [snoc] at h m
      · have e : write u 0 = write v 0 := by unfold single at h; linarith only [h]
        rw [ih m e]
      · exact False.elim (by linarith only [high u,low v,h])
      · exact False.elim (by linarith only [low u,high v,h])
      · have e : write u 0 = write v 0 := by unfold pair at h; linarith only [h]
        rw [ih m e]

/-- A single count and a prescribed bias, tested in the unrestricted binary orbit.
The slot stream is chosen before the clock duration or either bias. -/
theorem compare (k : ℕ) :
    ∃ p : ℕ → Slot, ∀ {s t : ℚ}, Bias s → Trace s → ∀ (b : Bias t) (n : ℕ) (v : List Bool),
    orbit (source b) v = target (p 0) n s ↔
      ∃ u, cost u = n ∧ u.count true = k ∧ write u s = t ∧
        v = expand (blocks u ++ [211,(p k).gap,4]) := by
  obtain ⟨p,r,g,e⟩ := isolate k
  refine ⟨p,?_⟩
  intro s t a h b n v
  rw [language _ (r n) a]
  constructor
  · rintro ⟨u,z,w,hc,⟨ha,rfl,hw⟩,rfl⟩
    have m := (g _).mp ha
    obtain ⟨l,q⟩ := h.write u a
    rw [m,e] at hw
    obtain ⟨rfl,ht⟩ := (readout l b q).mp hw
    exact ⟨u,hc,m,ht,by rw [m]⟩
  · rintro ⟨u,hc,m,ht,rfl⟩
    obtain ⟨l,q⟩ := h.write u a
    refine ⟨u,[],_,hc,⟨(g _).mpr m,?_,?_⟩,rfl⟩
    · rw [m]
    · rw [m,e]
      exact (readout l b q).mpr ⟨rfl,ht⟩

/-- For every script there is exactly one successful physical word, and
even the duration is forced. Only the pair count is needed to set the gaps. -/
theorem force (k : ℕ) :
    ∃ a : Slot, ∃ j : ℕ, ∀ u : List Bool, u.count true = k → ∀ n v,
    orbit (source (written u)) v = target a n 0 ↔
      n = cost u ∧ v = expand (blocks u ++ [211,j,4]) := by
  obtain ⟨p,h⟩ := compare k
  refine ⟨p 0,(p k).gap,?_⟩
  intro u hu n v
  rw [h Bias.zero Trace.zero]
  constructor
  · rintro ⟨w,hc,m,e,rfl⟩
    obtain rfl := unique (m.trans hu.symm) e
    exact ⟨hc.symm,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨u,rfl,hu,rfl,rfl⟩

end MatrixMortality.Fuse
