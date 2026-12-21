import MatrixMortality.FuseParse

/-!
# Selecting a count in an unrestricted binary orbit

True adds one. False acts by x ↦ 13545/(41+64x). At a reading of
duration n, a pair uses two units and advances the slot index once.
The last guard changes the rational target for the remaining word.
-/

namespace MatrixMortality.Fuse

/-- All words, in matrix order, starting at a given point. -/
def orbit (r : Source) : List Bool → ℚ
  | [] => r.point
  | true :: w => 1 + orbit r w
  | false :: w => 13545/(41+64*orbit r w)

/-- A gap is the number of additions immediately following a false. -/
def expand : List ℕ → List Bool
  | [] => []
  | j :: w => false :: (List.replicate j true ++ expand w)

/-- The block alphabet: false for a single, true for a pair. -/
def blocks : List Bool → List ℕ
  | [] => []
  | false :: u => 210 :: blocks u
  | true :: u => 82 :: 0 :: blocks u

/-- Time used by the blocks. -/
def cost (u : List Bool) := u.length + u.count true

/-- The bias after peeling the blocks in order. -/
def write : List Bool → ℚ → ℚ
  | [], s => s
  | false :: u, s => write u (single s)
  | true :: u, s => write u (pair s)

/-- The load law is needed through the last trial, possibly one tick early. -/
def Ribbon (p : ℕ → Slot) (n : ℕ) : Prop :=
  ∀ i, 2*i < n → (p (i+1)).load = 16641*(p i).load

/-- Prescribed blocks, a long gap, its guard and the remaining point. -/
def Script (r : Source) (p : ℕ → Slot) (s : ℚ) (u : List Bool) (z : List ℕ) (w : List ℕ) : Prop :=
  let a := p (u.count true)
  Armed a.shift ∧ w = blocks u ++ 211 :: a.gap :: 4 :: z ∧ value r z = rest (write u s) a.shift

variable {r : Source} {p : ℕ → Slot} {n : ℕ} {s : ℚ} {w : List ℕ}

private theorem cost_single (u : List Bool) : cost (false :: u) = cost u+1 := by
  simp [cost, Nat.add_right_comm]

private theorem cost_pair (u : List Bool) : cost (true :: u) = cost u+2 := by
  simp [cost]
  omega

private theorem cut (rh : Ribbon p n) (h : Bias s) (v : value r w = target (p 0) n s) :
    ∃ u z, cost u = n ∧ Script r p s u z w := by
  induction n using Nat.strong_induction_on generalizing p s w with
  | h n ih =>
    cases n with
    | zero =>
      obtain ⟨ha,z,rfl,hz⟩ := (timeout_iff _ h).mp v
      exact ⟨[],z,rfl,ha,rfl,hz⟩
    | succ n =>
      rcases clock_cut h (rh 0 (by omega)) v with ⟨l,rfl,hl⟩ | ⟨m,l,rfl,rfl,hl⟩
      · have r' : Ribbon p n := fun i hi => rh i (by omega)
        obtain ⟨u,z,hc,hh⟩ := ih n (by omega) r' h.single hl
        refine ⟨false :: u,z,by rw [cost_single,hc],?_⟩
        simpa [Script,blocks,write] using hh
      · have r' : Ribbon (fun i => p (i+1)) m := fun i hi => rh (i+1) (by omega)
        obtain ⟨u,z,hc,hh⟩ := ih m (by omega) r' h.pair hl
        refine ⟨true :: u,z,by rw [cost_pair,hc],?_⟩
        simpa [Script,blocks,write] using hh

private theorem spell (u : List Bool) (z : List ℕ) (rh : Ribbon p (cost u)) (h : Bias s)
    (ha : Armed (p (u.count true)).shift)
    (hz : value r z = rest (write u s) (p (u.count true)).shift) :
    value r (blocks u ++ 211 :: (p (u.count true)).gap :: 4 :: z) = target (p 0) (cost u) s := by
  induction u generalizing p s with
  | nil => exact (timeout_iff _ h).mpr ⟨ha,z,rfl,hz⟩
  | cons t u ih =>
    cases t with
    | false =>
      have hc : (false :: u).count true = u.count true := by simp
      simp only [cost_single, blocks, List.cons_append, hc, write] at rh ha hz ⊢
      have r' : Ribbon p (cost u) := fun i hi => rh i (by omega)
      exact single_step h (ih r' h.single ha hz)
    | true =>
      rw [cost_pair] at rh ⊢
      have r' : Ribbon (fun i => p (i+1)) (cost u) := fun i hi => rh (i+1) (by omega)
      simp only [blocks,List.cons_append,List.count_cons_self,write] at ha hz ⊢
      exact double_step h (rh 0 (by omega)) (ih r' h.pair ha hz)

private theorem initial_run (r : Source) (j : ℕ) (w : List Bool) :
    orbit r (List.replicate j true ++ w) = j + orbit r w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append, orbit, ih, Nat.cast_succ]
    ring

theorem orbit_expand (r : Source) (w : List ℕ) : orbit r (expand w) = value r w := by
  induction w with
  | nil => rfl
  | cons j w ih => rw [expand, orbit, initial_run, ih, value]

private theorem split (v : List Bool) : ∃ j w, v = List.replicate j true ++ expand w := by
  induction v with
  | nil => exact ⟨0,[],rfl⟩
  | cons t v ih =>
    obtain ⟨j,w,rfl⟩ := ih
    cases t with
    | false => exact ⟨0,j :: w,rfl⟩
    | true => exact ⟨j+1,w,by rw [List.replicate_succ,List.cons_append]⟩

private theorem raw {v : List Bool} {a : Slot} (h : Bias s) (e : orbit r v = target a n s) :
    ∃ w, v = expand w ∧ value r w = target a n s := by
  obtain ⟨j,w,rfl⟩ := split v
  rw [initial_run,orbit_expand] at e
  have div : (64 : ℤ) ∣ j := by
    refine Local.multiple ?_
    have z := Local.sub (target_lane a n h) (value_lane r w)
    convert z using 1
    rw [← e]
    push_cast
    ring
  have hi := (target_bounds a n h).2.1
  have small : (j : ℚ) < 2 := by linarith only [hi,e,(value_bound r w).1]
  have lim : j < 2 := by exact_mod_cast small
  obtain rfl : j = 0 := by omega
  exact ⟨w,rfl,by simpa using e⟩

/-- Exact equality of languages, including the unconstrained suffix. -/
theorem language (r : Source) (rh : Ribbon p n) (h : Bias s) (v : List Bool) :
    orbit r v = target (p 0) n s ↔
    ∃ u z w, cost u = n ∧ Script r p s u z w ∧ v = expand w := by
  constructor
  · intro e
    obtain ⟨w,rfl,hw⟩ := raw h e
    obtain ⟨u,z,hc,hh⟩ := cut rh h hw
    exact ⟨u,z,w,hc,hh,rfl⟩
  · rintro ⟨u,z,w,rfl,hh,rfl⟩
    obtain ⟨ha,rfl,hz⟩ := hh
    exact (orbit_expand r _).trans (spell u z rh h ha hz)

end MatrixMortality.Fuse
