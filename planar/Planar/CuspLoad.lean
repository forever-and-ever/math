import Planar.CuspTurn

/-! # Equivalence with the fixed counter machine -/

namespace Planar.Cusp
open Mortality.SourceMachine Shuttle Leg

variable {n s t x l j : ℕ} {S : Finset Mark} {r : Task}

private def notch (x l : ℕ) := out.tip 0 x l

private def landing (x l : ℕ) (r : Task) (j : ℕ) :=
  (back r).tip (notch x l).x (notch x l).y j

private theorem forced (fits : Aligned (insert (landing x l r j) (insert (notch x l) S))) :
    x = l+1 ∧ x = r.quota * (j+1) := by
  have a : (notch x l).y = 0 := fits _ (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have b : (landing x l r j).x = 0 := fits _ (Finset.mem_insert_self ..)
  simp only [notch, landing, tip, sx, sy] at a b
  have h : (x : ℤ) = r.quota * ((j : ℤ)+1) := by
    rw [mul_assoc] at b
    omega
  exact ⟨by omega,by exact_mod_cast h⟩

private theorem returns (len : x = l+1) (paid : x = r.quota*(j+1)) :
    landing x l r j = seed (5*(r.gain*(j+1))) := by
  have h : (x : ℤ) = r.quota * ((j : ℤ)+1) := by exact_mod_cast paid
  simp only [landing,notch,tip,sx,sy,color,seed,Mark.mk.injEq,Int.natCast_mul,
    Int.natCast_add,Int.natCast_one]
  rw [mul_assoc, mul_assoc]
  exact ⟨by omega,by omega,trivial⟩

theorem Trace.sound {w} (path : Trace s w) (active : Active n s x) (h : Log 0 x S)
    (hit : run w (due 0 x S) = 0) : U2Halts n := by
  induction path generalizing x S with
  | stop => exact active.halt
  | @fire s t r w l j order _ ok tail ih =>
    obtain ⟨u,p⟩ := h.extend out l
    obtain ⟨v,q⟩ := p.extend (back r) j
    rw [run_append, run_stay, run_append, run_append, record _ _ _ _ _ u,
      record _ _ _ _ _ v] at hit
    obtain ⟨len,paid⟩ := forced (x := x) (l := l) (r := r) (j := j) (tail.aligned q hit)
    have endLog : Log (landing x l r j).x (landing x l r j).y
        (insert (landing x l r j) (insert (notch x l) S)) := q
    have endHit : run w (due (landing x l r j).x (landing x l r j).y
        (insert (landing x l r j) (insert (notch x l) S))) = 0 := hit
    rw [returns len paid] at endLog endHit
    exact ih (active.step order paid ok) endLog endHit

/-- Only this natural number depends on the instance. -/
def query (n : ℕ) : ℕ := 324^(2^n) + 6

private theorem amount (n : ℕ) : due 0 (2^n : ℕ) {root,seed (2^n)} = -(query n : ℚ) := by
  have pos : (324 : ℚ)^(2^n) ≠ 0 := by positivity
  have fresh : root ∉ ({seed (2^n)} : Finset Mark) := by simp [root,seed]
  rw [due, bill, Finset.sum_insert fresh, Finset.sum_singleton]
  simp only [root,seed, Mark.weight, Mark.charge, scale, zpow_zero, one_mul,
    Bool.false_eq_true, ↓reduceIte, query, Nat.cast_add]
  rw [zpow_natCast, Nat.cast_pow]
  norm_num
  field_simp
  ring

private def Reached (n s x : ℕ) :=
  ∃ S, Log 0 x S ∧ Band true 0 x 0 S ∧
    ∃ u, (∀ w, Trace s w → Trace 1 (u ++ w)) ∧ run u (-(query n : ℚ)) = due 0 x S

private theorem beginRun (n : ℕ) : Reached n 1 (2^n) := by
  have pos : 0 < 2^n := by positivity
  refine ⟨_,launch _ pos,⟨by omega,by simp,?_⟩,[],fun _ h => h,(amount n).symm⟩
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl | mem
  · simp [root]
  · rw [Finset.mem_singleton.mp mem]
    simp [seed]

private theorem stretch (path : Band true 0 x 0 S) (len : x = l+1) (paid : x = r.quota*(j+1)) :
    Band true 0 (5*(r.gain*(j+1)) : ℕ) 0
      (insert (seed (5*(r.gain*(j+1)))) (insert (notch x l) S)) := by
  have high : x < 5*(r.gain*(j+1)) := by
    rw [paid]
    cases r <;> simp only [Task.quota,Task.gain] <;> omega
  refine ⟨by omega, by simp, fun a ha => ?_⟩
  rcases Finset.mem_insert.mp ha with rfl | rest
  · simp only [seed, ↓reduceIte]
    exact ⟨trivial,by omega,le_rfl⟩
  · rcases Finset.mem_insert.mp rest with rfl | mem
    · simp [notch,tip,sx,sy,color]
      omega
    · have pos := path.2.2 a mem
      cases c : a.vertical <;> simp only [c, Bool.false_eq_true, ↓reduceIte] at pos ⊢ <;> omega

private theorem advance (n : ℕ) : Advances (Reached n) := by
  rintro s t i r order high pos ok ⟨S,h,band,u,path,start⟩
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  let x := r.quota*(j+1)
  obtain ⟨l,len⟩ : ∃ l, x = l+1 := by
    refine ⟨x-1, ?_⟩
    unfold x
    cases r <;> simp only [Task.quota] <;> omega
  obtain ⟨f,p⟩ := h.extend out l
  obtain ⟨g,q⟩ := p.extend (back r) j
  have endLog : Log (landing x l r j).x (landing x l r j).y
      (insert (landing x l r j) (insert (notch x l) S)) := q
  have turn := returns (r := r) (j := j) len rfl
  rw [turn] at endLog
  refine ⟨_,endLog,stretch band len rfl,u ++ stay ++ out.stroke l ++ (back r).stroke j,?_,?_⟩
  · intro w tail
    simp only [List.append_assoc]
    exact path _ (.fire l j order high ok tail)
  · rw [run_append,run_append,run_append,start,run_stay,record _ _ _ _ _ f,
      record _ _ _ _ _ g]
    change due (landing x l r j).x (landing x l r j).y
      (insert (landing x l r j) (insert (notch x l) S)) = _
    rw [turn]
    rfl

theorem incidence (n : ℕ) :
    (∃ w, Trace 1 w ∧ run w (-(query n : ℚ)) = 0) ↔ U2Halts n := by
  constructor
  · rintro ⟨w,path,hit⟩
    rw [← amount] at hit
    exact path.sound (Active.start _) (launch _ (by positivity)) hit
  · intro halt
    obtain ⟨x,_,S,_,band,u,path,start⟩ := followLoad _ (beginRun n) (advance n) halt
    obtain ⟨v,wash,endHit⟩ := band.complete
    exact ⟨_,path _ (.stop wash),by rw [run_append, start, run_append, run_stay, endHit]⟩

end Planar.Cusp
