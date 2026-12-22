import Planar.CuspKeys

/-! # The two erasing sweeps

A vertical sweep down to a guessed row is followed by a horizontal
sweep to the right. Either sweep may be empty. At each departure
there is a free choice whether to erase a mark.
-/

namespace Planar.Cusp

/-- The negative outstanding weight in the current chart. -/
def due (x y : ℤ) (S : Finset Mark) := -(scale x y * bill S)

variable {S : Finset Mark} {a : Mark}

theorem due_add (h : a ∉ S) : due a.x a.y (insert a S) = due a.x a.y S - a.charge := by
  have pos := (scale_pos a.x a.y).ne'
  rw [due, bill, Finset.sum_insert h, Mark.weight, mul_add, mul_div_cancel₀ _ pos]
  unfold due bill
  ring

/-- Horizontal displacement of an erasing step. -/
def dx (b : Bool) : ℤ := if b then 0 else 1

/-- Vertical displacement of an erasing step. -/
def dy (b : Bool) : ℤ := if b then -1 else 0

/-- Erase optionally at departure, then move down or to the right. -/
def scrape (b d : Bool) :=
  shift true (if d then (if b then 6 else 1) else 0) ++ zoom (dx b) (dy b)

theorem scrape_ne (b d : Bool) : scrape b d ≠ [] :=
  fun h => zoom_ne _ _ (List.append_eq_nil_iff.mp h).2

private theorem erase_step (b d : Bool) (x y : ℤ) (z : ℚ) :
    run (scrape b d) z = due (x+dx b) (y+dy b) S ↔
      z = due x y S - (if d then (Mark.mk x y b).charge else 0) := by
  rw [scrape, run_append, run_zoom, run_shift, due, scale_add, due]
  have nz := (scale_pos (dx b) (dy b)).ne'
  rw [mul_right_comm, neg_mul_eq_neg_mul, mul_comm _ (scale (dx b) (dy b)),
    mul_right_inj' nz, eq_sub_iff_add_eq]
  cases b <;> cases d <;> norm_num [Mark.charge]

/-- From the given sweep onwards, including the final slope corrections. -/
inductive Wash : Bool → Word → Prop
  | done {w} : Pad w → Wash false (stay ++ w)
  | turn {w} : Wash false w → Wash true (stay ++ w)
  | step (b d : Bool) {w} : Wash b w → Wash b (scrape b d ++ w)

/-- Sites available in a sweep with turn row t. -/
def Band (b : Bool) (x y t : ℤ) (S : Finset Mark) :=
  t ≤ y ∧ (b = false → t = y) ∧ ∀ m ∈ S,
    if m.vertical then m.x = x ∧ t < m.y ∧ m.y ≤ y else m.y = t ∧ x ≤ m.x

variable {x y t : ℤ} {b : Bool} {w : Word}

theorem Band.tracks (h : Band b x y t S) : Tracks S := by
  rintro ⟨i,j,c⟩ hm ⟨k,l,d⟩ hn same diff
  have m := h.2.2 _ hm
  have n := h.2.2 _ hn
  change c = d at same
  subst d
  cases c <;> simp [Later] at m n diff ⊢ <;> omega

private theorem Band.depart (h : Band b (x+dx b) (y+dy b) t S) :
    (⟨x,y,b⟩ : Mark) ∉ S ∧ Band b x y t (insert ⟨x,y,b⟩ S) := by
  obtain ⟨bound, stop, all⟩ := h
  constructor
  · intro mem
    have pos := all _ mem
    cases b <;> simp [dx,dy] at pos
  · refine ⟨?_, ?_, fun m mem => ?_⟩
    · cases b <;> simp [dy] at bound <;> omega
    · intro e
      simpa [e,dy] using stop e
    · rcases Finset.mem_insert.mp mem with rfl | old
      · cases b <;> simp [dy] at bound stop ⊢ <;> omega
      · have pos := all _ old
        cases b <;> cases c : m.vertical <;> simp [c,dx,dy] at pos stop ⊢ <;> omega

theorem Wash.sound (h : Wash b w) {z : ℚ} (hit : run w z = 0) (x y : ℤ) :
    ∃ S t, Band b x y t S ∧ z = due x y S := by
  induction h generalizing x y z with
  | done pad =>
    have zero := (pad.zero z).mp (by simpa only [run_append, run_stay] using hit)
    exact ⟨∅, y, by simp [Band], by simp [zero, due, bill]⟩
  | turn _ ih =>
    obtain ⟨E,t,hE,hz⟩ := ih (by simpa only [run_append, run_stay] using hit :
      run _ z = 0) x y
    exact ⟨E,t,⟨hE.1,by simp,hE.2.2⟩,hz⟩
  | step b d _ ih =>
    rw [run_append] at hit
    obtain ⟨E,t,hE,hz⟩ := ih hit (x+dx b) (y+dy b)
    obtain ⟨fresh,extend⟩ := hE.depart
    have prev := (erase_step b d x y z).mp hz
    cases d with
    | false =>
      exact ⟨E,t,⟨extend.1,extend.2.1,fun m hm =>
        extend.2.2 m (Finset.mem_insert_of_mem hm)⟩,by simpa using prev⟩
    | true => exact ⟨_,t,extend,prev.trans (due_add fresh).symm⟩

private theorem Band.advance (h : Band b x y t S) (move : b = true → t < y) :
    Band b (x+dx b) (y+dy b) t (S.erase ⟨x,y,b⟩) := by
  obtain ⟨bound, stop, all⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · cases b <;> simp [dy] at move ⊢ <;> omega
  · intro e
    simpa [e,dy] using stop e
  · rintro ⟨i,j,c⟩ hm
    obtain ⟨diff, mem⟩ := Finset.mem_erase.mp hm
    have pos := all _ mem
    cases b <;> cases c <;> simp [dx,dy] at diff pos stop ⊢ <;> omega

private theorem prepend {v : Word} (path : Wash b v)
    (hit : run v (due (x+dx b) (y+dy b) (S.erase ⟨x,y,b⟩)) = 0) :
    ∃ u, Wash b u ∧ run u (due x y S) = 0 := by
  let m := Mark.mk x y b
  by_cases mem : m ∈ S
  · refine ⟨_, .step b true path, ?_⟩
    have eq := due_add (Finset.notMem_erase m S)
    rw [Finset.insert_erase mem] at eq
    rw [run_append, (erase_step b true x y _).mpr eq]
    exact hit
  · refine ⟨_, .step b false path, ?_⟩
    have eq : due x y S = due x y (S.erase m) - (if false then m.charge else 0) := by
      simp [Finset.erase_eq_of_notMem mem]
    rw [run_append, (erase_step b false x y _).mpr eq]
    exact hit

private theorem row (h : Band false x y t S) (n : ℕ) (bound : ∀ a ∈ S, a.x < x+n) :
    ∃ w, Wash false w ∧ run w (due x y S) = 0 := by
  induction n generalizing x S with
  | zero =>
    have empty : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun a ha => ?_)
      have pos := h.2.2 a ha
      have high := bound a ha
      split at pos <;> omega
    exact ⟨_, .done .nil, by simp [run_stay, empty, due, bill]⟩
  | succ n ih =>
    have step := h.advance (by simp)
    rw [show dy false = 0 by rfl, add_zero] at step
    obtain ⟨v,path,hit⟩ := ih step (fun a ha => by
      have high := bound a (Finset.mem_of_mem_erase ha)
      simp [dx]
      omega)
    exact prepend path (by simpa [dy] using hit)

theorem Band.complete (h : Band true x y t S) : ∃ w, Wash true w ∧ run w (due x y S) = 0 := by
  obtain ⟨n, dist⟩ : ∃ n : ℕ, y = t+n := ⟨(y-t).toNat, by have := h.1; omega⟩
  induction n generalizing y S with
  | zero =>
    obtain ⟨r,hr⟩ : ∃ r, ∀ a ∈ S, a.x ≤ r := by
      rcases S.eq_empty_or_nonempty with nil | ne
      · exact ⟨0, by simp [nil]⟩
      · obtain ⟨a, _, top⟩ := S.exists_max_image Mark.x ne
        exact ⟨a.x, top⟩
    have base : Band false x y t S := ⟨h.1,fun _ => by omega,h.2.2⟩
    obtain ⟨v,path,hit⟩ := row base ((r-x).toNat+1) (fun a ha => by
      have top : a.x ≤ r := hr a ha
      omega)
    exact ⟨_,.turn path,by rw [run_append, run_stay, hit]⟩
  | succ n ih =>
    have step := h.advance (fun _ => by omega)
    rw [show dx true = 0 by rfl, add_zero] at step
    obtain ⟨v,path,hit⟩ := ih step (by simp [dy]; omega)
    exact prepend path (by simpa [dx] using hit)

end Planar.Cusp
