import MatrixMortality.ReturnStencil

/-!
# Justification of the finite digit range

The present reset predicts the eighth coefficient at the next index.
At a gate the ninth-coefficient equation supplies the analogous bound.
Thus a digit of arbitrary initial size must occur in the finite list.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x : ℚ} {s : Place q} {g : Dial q} {i k m : ℕ} {p : Jet} {e b lo d : ℤ}
  {ds rest full : List ℤ}

theorem ninth_reset (a : Route g s (m+1) b (e-1) x (shave p e)) :
    e ≤ ((p 9).natAbs:ℤ)+2 := by
  have t := a.bound
  have line : shave p e 8 = p 9 := by simp [shave,power]
  rw [line] at t
  omega

theorem Route.ninth (a : Route g s (m+2) b lo x p) :
    ∃ e : ℤ, lo ≤ e ∧ p 0 = turn e ∧ (e+p 0*p 8).natAbs ≤ 5 ∧
      e ≤ ((p 9).natAbs:ℤ)+3 := by
  obtain ⟨_,e,le,par,_,out⟩ := a
  refine ⟨e,le,par,?_⟩
  rcases out with ⟨bit,_,_,tail⟩|⟨_,_,_,_,_,h,j,f,u,last⟩
  · have bound := ninth_reset tail
    omega
  · have line := u.equation
    have high := f.high
    have low := f.low
    have final := last (by omega)
    constructor
    · omega
    · rcases turn_sign e with v|v <;> rw [par,v] at final <;>
        simp only [neg_mul,one_mul] at final <;> omega

/-- Offset of the first unexposed digit at the entrance to index i. -/
structure Roll (i k : ℕ) (full ds rest : List ℤ) : Prop where
  /-- Exposed digits are stored in reverse order. -/
  history : ds.reverse ++ rest = full
  /-- No step down past minus one after a negative digit. -/
  safe : Safe (ds.headD 0) rest
  /-- Place at which the next digit first contributes. -/
  offset : i+k = 6+7*ds.length
  /-- It has not yet affected the signed prefix. -/
  start : 8 ≤ k
  /-- It is at most a block away. -/
  stop : k ≤ 14

/-- Reveal what is necessary at this index, nothing more. -/
theorem Roll.expose (r : Roll i k full ds rest) (len : full.length = 5)
    (count : i+m = 28) (floor : -6-(i:ℤ) ≤ lo)
    (a : Route g s (m+1) b lo x (paint k p rest)) :
    ∃ j u bits future, (u,bits) ∈ extend i p ds ∧ paint k p rest = paint (j+1) u future ∧
      Roll (i+1) j full bits future ∧ 8 ≤ j ∧ (i%7 ≠ 4 → 9 ≤ j) := by
  have low := r.start
  have high := r.stop
  have off := r.offset
  have size : ds.length+rest.length=5 := by simpa [← r.history] using len
  by_cases current : k = 8
  · subst k
    have atFive : i%7 = 5 := by omega
    cases rest with
    | nil => simp at size; omega
    | cons d tail =>
      have ne := r.safe
      change (ds.headD 0 < 0 → -1 ≤ d) ∧ Safe d tail at ne
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨e,le,par,abs,bound⟩ := a.ninth
        rw [paint,paint_early _ _ (show 0 < 8+7 by decide)] at par
        rw [paint,paint_early _ _ (show 0 < 8+7 by decide),
          paint_early _ _ (show 8 < 8+7 by decide)] at abs
        rw [paint,paint_early _ _ (show 9 < 8+7 by decide)] at bound
        have cap := extend_bound par abs (floor.trans le) bound
        refine ⟨14,_,_,tail,extend_hit atFive ne.1 cap,rfl,?_,by decide,by simp⟩
        exact ⟨by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append]
          using r.history,ne.2,by rw [List.length_cons]; omega,by decide,by decide⟩
  · have idle : i%7 ≠ 5 := by omega
    refine ⟨k-1,p,ds,rest,extend_idle idle,?_,?_,by omega,by omega⟩
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    · exact ⟨r.history,r.safe,by omega,by omega,by omega⟩

end MatrixMortality.ReturnHinge
