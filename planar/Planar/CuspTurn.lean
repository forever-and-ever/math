import Planar.CuspWash
import Planar.LoadPath

/-! # Recording a load transfer

One guessed count reaches the horizontal axis; a second guessed count
returns to the vertical axis. Even incorrect guesses increase both
heights. This is what licenses the use of cancellation before either
guess has been validated.
-/

namespace Planar.Cusp
open Shuttle

/-- The two parts of a guessed transfer. -/
inductive Leg
  | out
  | back (r : Task)

namespace Leg

/-- Horizontal displacement per step of the leg. -/
def sx : Leg → ℤ
  | out => 5
  | back r => -5 * r.quota

/-- Vertical displacement per step of the leg. -/
def sy : Leg → ℤ
  | out => -1
  | back r => 5 * r.gain

/-- The tag for the final step. -/
def color : Leg → Bool
  | out => false
  | back _ => true

/-- A step without a mark. -/
def plain (a : Leg) := zoom a.sx a.sy

/-- A step recording a mark on arrival. -/
def ink (a : Leg) := a.plain ++ shift false (if a.color then 6 else 1)

/-- A positive run with only its last step marked. -/
def stroke (a : Leg) (n : ℕ) := copies a.plain n ++ a.ink

theorem plain_ne (a : Leg) : a.plain ≠ [] := zoom_ne _ _

theorem ink_ne (a : Leg) : a.ink ≠ [] :=
  fun h => a.plain_ne (List.append_eq_nil_iff.mp h).1

/-- Site and tag at the end of a stroke with n unmarked steps. -/
def tip (a : Leg) (x y : ℤ) (n : ℕ) : Mark :=
  ⟨x + a.sx * (n+1), y + a.sy * (n+1), a.color⟩

theorem rises (a : Leg) (x y : ℤ) (n : ℕ) :
    x+y < (a.tip x y n).x + (a.tip x y n).y ∧
    x+2*y < (a.tip x y n).x + 2*(a.tip x y n).y := by
  cases a with
  | out => simp [tip, sx, sy]; omega
  | back r => cases r <;> simp [tip, sx, sy, Task.quota, Task.gain] <;> omega

private theorem total (a : Leg) (x y : ℤ) (n : ℕ) :
    scale (a.tip x y n).x (a.tip x y n).y = scale x y * scale a.sx a.sy ^ (n+1) := by
  rw [tip, scale_add]
  have f (z : ℤ) (b : ℚ) : b^(z*(n+1 : ℤ)) = (b^z)^(n+1) := by
    rw [zpow_mul, ← Int.natCast_succ, zpow_natCast]
  simp only [scale, f, mul_pow]

theorem record (a : Leg) (x y : ℤ) (n : ℕ) (S : Finset Mark)
    (fresh : a.tip x y n ∉ S) :
    run (a.stroke n) (due x y S) =
      due (a.tip x y n).x (a.tip x y n).y (insert (a.tip x y n) S) := by
  have action : ∀ z, run a.plain z = scale a.sx a.sy * z := run_zoom _ _
  rw [due_add fresh, stroke, ink, run_append, run_append, run_copies action, action,
    run_shift, due, due, total, pow_succ]
  cases c : a.color <;> simp [Mark.charge, tip, c] <;> ring

end Leg

/-- The horizontal anchor forcing the erasing row. -/
def root : Mark := ⟨0,0,false⟩

/-- The vertical anchor at the current load. -/
def seed (x : ℕ) : Mark := ⟨0,x,true⟩

/-- A chain of recorded turns, including the two permanent axis anchors. -/
structure Log (x y : ℤ) (S : Finset Mark) : Prop where
  chain : Chain S
  bound : ∀ m ∈ S, m.x+m.y ≤ x+y ∧ m.x+2*m.y ≤ x+2*y
  origin : root ∈ S
  start : ∃ n, seed n ∈ S

variable {x y : ℤ} {S : Finset Mark}

theorem launch (n : ℕ) (pos : 0 < n) : Log 0 n {root,seed n} := by
  refine ⟨?_,?_,by simp,⟨n,by simp⟩⟩
  · intro a ha b hb diff
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Later,root,seed] at diff ⊢ <;> omega
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | other
    · simp [root]
    · rw [Finset.mem_singleton.mp other]
      simp [seed]

theorem Log.extend (h : Log x y S) (a : Leg) (n : ℕ) :
    a.tip x y n ∉ S ∧
    Log (a.tip x y n).x (a.tip x y n).y (insert (a.tip x y n) S) := by
  obtain ⟨u,v⟩ := a.rises x y n
  have ahead (m) (hm : m ∈ S) : Later (a.tip x y n) m :=
    ⟨lt_of_le_of_lt (h.bound m hm).1 u, lt_of_le_of_lt (h.bound m hm).2 v⟩
  obtain ⟨k,hk⟩ := h.start
  refine ⟨fun mem => u.not_ge (h.bound _ mem).1,?_,?_,Finset.mem_insert_of_mem h.origin,
    ⟨k,Finset.mem_insert_of_mem hk⟩⟩
  · intro m hm p hp diff
    rcases Finset.mem_insert.mp hm with rfl | old
    · exact .inl (ahead p ((Finset.mem_insert.mp hp).resolve_left diff.symm))
    · rcases Finset.mem_insert.mp hp with rfl | prev
      · exact .inr (ahead _ old)
      · exact h.chain _ old _ prev diff
  · intro m hm
    rcases Finset.mem_insert.mp hm with rfl | old
    · exact ⟨le_rfl,le_rfl⟩
    · exact ⟨(ahead _ old).1.le,(ahead _ old).2.le⟩

open Leg

/-- The fixed regular program. All word parameters are guesses. -/
inductive Trace : ℕ → Word → Prop
  | stop {w} : Wash true w → Trace 278 (stay ++ w)
  | fire {s t r w} (l j : ℕ) : Order s r t → t ≤ 278 → r.accepts (j+1) → Trace t w →
      Trace s (stay ++ (out.stroke l ++ ((back r).stroke j ++ w)))

/-- Both types of recorded turn are on their required axes. -/
def Aligned (S : Finset Mark) := ∀ m ∈ S, if m.vertical then m.x = 0 else m.y = 0

theorem Log.aligned (h : Log x y S) {w} (wash : Wash true w) (hit : run w (due x y S) = 0) :
    Aligned S := by
  obtain ⟨E,t,band,eq⟩ := wash.sound hit x y
  have cost := mul_left_cancel₀ (scale_pos x y).ne' (neg_inj.mp eq)
  have same : S = E := cancel h.chain band.tracks cost
  subst E
  obtain ⟨k,hk⟩ := h.start
  have row : (0 : ℤ) = t := (show (0 : ℤ) = t ∧ x ≤ 0 from band.2.2 root h.origin).1
  have col : (0 : ℤ) = x :=
    (show (0 : ℤ) = x ∧ t < k ∧ (k : ℤ) ≤ y from band.2.2 (seed k) hk).1
  intro m hm
  have pos := band.2.2 m hm
  cases c : m.vertical <;> simp [c] at pos ⊢ <;> omega

theorem Trace.aligned {s w} (path : Trace s w) (h : Log x y S)
    (hit : run w (due x y S) = 0) : Aligned S := by
  induction path generalizing x y S with
  | stop wash => exact h.aligned wash (by simpa only [run_append, run_stay] using hit)
  | @fire s t r w l j _ _ _ _ ih =>
    obtain ⟨u,p⟩ := h.extend out l
    obtain ⟨v,q⟩ := p.extend (back r) j
    rw [run_append, run_stay, run_append, run_append, record _ _ _ _ _ u,
      record _ _ _ _ _ v] at hit
    have aligned := ih q hit
    exact fun m hm => aligned m (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))

end Planar.Cusp
