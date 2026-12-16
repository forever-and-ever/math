import MatrixMortality.ReturnFilm

/-!
# Comparing the two readings of a word

Cancel the common coefficients before passing to the next one. The
modulus need only distinguish individual differences.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Evaluation with an explicit cutoff. -/
def ink (q : ℚ) : ℕ → Jet → ℚ
  | 0, _ => 0
  | n+1, p => p 0 + q * ink q n (skip p)

variable {q x y : ℚ} {s : Place q} {g : Dial q} {n m B C N : ℕ} {p r : Jet}

theorem ink_mem (s : Place q) (n : ℕ) (p : Jet) : ink q n p ∈ s.ring := by
  induction n generalizing p with
  | zero => exact s.ring.zero_mem
  | succ n ih => exact s.ring.add_mem (s.cast _) (s.ring.mul_mem s.small (ih _))

theorem Film.read (h : Film s B n x p) : Reads s n x (ink q n p) := by
  induction h with
  | endAt p i => exact ⟨s.ring.zero_mem,_,i,by simp [ink]⟩
  | @next _ _ r _ _ ih =>
    have add := (Reads.exact_of (s.cast (r 0))).add (ih.shift 1)
    simpa only [Nat.add_comm 1,pow_one,ink] using add

theorem Film.leading (h : Film s B (n+1) x p) : Reads s 1 x (p 0) := by
  obtain ⟨_,_,t,rfl⟩ := h.split
  exact ⟨s.cast _,_,t.integral,by rw [pow_one]⟩

theorem Film.identify (h : Film s B n x p) (hq : q ≠ 0) (mle : m ≤ n)
    (k : Reads s m x (ink q m r)) (small : ∀ i < m, (p i-r i).natAbs < N)
    (clear : Clear s N) : ∀ j < m, p j = r j := by
  induction m generalizing n x p r with
  | zero => exact fun _ j => (Nat.not_lt_zero _ j).elim
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      have head : Reads s 1 x (r 0) := k.coarsen (by omega)
        ⟨s.cast _,_,ink_mem s m (skip r),by rw [ink,pow_one]⟩
      have lead := h.leading.symm.trans head
      have ce : Reads s 1 (↑(p 0-r 0)) 0 := by
        rw [Int.cast_sub]
        exact (lead.sub (Reads.exact_of (s.cast _))).alter (sub_self _)
      have eq := sub_eq_zero.mp (clear.erase (small 0 (by omega)) ce)
      intro j hj
      cases j with
      | zero => exact eq
      | succ j =>
        obtain ⟨_,z,t,rfl⟩ := h.split
        have rem := k.sub (Reads.exact_of (s.cast (r 0)))
        rw [ink,eq,add_sub_cancel_left,add_sub_cancel_left,← Nat.add_comm 1 m] at rem
        have back : Reads s (1+m) (q^1*z) (q^1*ink q m (skip r)) := by
          simpa only [pow_one] using rem
        exact ih t (by omega) (Reads.cancel hq (ink_mem s m (skip r)) back)
          (fun i hi => small (i+1) (by omega)) _ (by omega)

theorem Signs.print (h : Signs s n x) :
    ∃ r : Jet, (∀ j < n, (r j).natAbs = 1) ∧ Reads s n x (ink q n r) := by
  induction h with
  | endAt i => exact ⟨fun _ => 0,by simp,⟨s.ring.zero_mem,_,i,by simp [ink]⟩⟩
  | @next k y b head _ ih =>
    obtain ⟨p,hp,read⟩ := ih
    obtain ⟨a,ha,rfl⟩ : ∃ a : ℤ, a.natAbs = 1 ∧ b = a := by
      rcases head with rfl|rfl
      · exact ⟨1,rfl,by simp⟩
      · exact ⟨-1,rfl,by simp⟩
    let r : Jet := fun j => match j with
      | 0 => a
      | i+1 => p i
    refine ⟨r,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact ha
      | succ j => exact hp j (by omega)
    · change Reads s (k+1) (a+q*y) (a+q*ink q k p)
      simpa only [Nat.add_comm 1,pow_one] using (Reads.exact_of (s.cast a)).add (read.shift 1)

theorem Credit.signs (c : Credit g s N B) (f : g.Fit s)
    (h : Film s B n x p) (mn : m ≤ n) (t : Signs s m x) :
    ∀ j < m, (p j).natAbs = 1 := by
  obtain ⟨r,hr,read⟩ := t.print
  have lim (i : ℕ) (hi : i < m) : (p i-r i).natAbs < 4*(N+B+10) := by
    have x := h.bound i (hi.trans_le mn)
    have y := hr i hi
    omega
  intro j hj
  rw [h.identify f.sign.ne mn read lim c.exact j hj,hr j hj]

theorem Credit.signed (c : Credit g s N B) (f : g.Fit s)
    (h : Film s B n x p) (mn : 8 ≤ n) {lo b : ℤ} (run : g.Run s b lo x) :
    signed p = true := by
  obtain ⟨e,_,_,_,y,t,rfl⟩ := run
  have sig := c.armed.signs f e (t.trail.inside f.window).2
  exact List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr
    (c.signs f h mn sig i (List.mem_range.mp hi))

end MatrixMortality.ReturnHinge
