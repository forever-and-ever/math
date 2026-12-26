import MatrixMortality.DigitPack

/-!
# A band of addresses in each allowed low residue

An edge from i to j carrying a stands for an original digit
cᵢ + v(a − cⱼ). The terms involving the intermediate vertices
telescope. Common terminal vertices therefore let a single block
absorb all carries for all initial residues.
-/

namespace MatrixMortality.DigitBand

variable {ι : Type*}

/-- Addresses of labelled paths, starting with the lowest digit. -/
inductive Run (v : ℤ) (E : ι → ι → ℤ → Prop) : ι → ι → ℕ → ℤ → Prop
  | empty (i : ι) : Run v E i i 0 0
  | step {i j l : ι} {n : ℕ} {a b : ℤ} :
      E i j a → Run v E j l n b → Run v E i l (n+1) (a+v*b)

/-- Unconstrained blocks in the original signed base. -/
inductive Code (v : ℤ) (D : ℤ → Prop) : ℕ → ℤ → Prop
  | zero : Code v D 0 0
  | put {n : ℕ} {a b : ℤ} : D a → Code v D n b → Code v D (n+1) (a+v*b)

variable {v B : ℤ} {E : ι → ι → ℤ → Prop} {D : ℤ → Prop} {i j l : ι}
  {a b : ℤ} {n k : ℕ} {c : ι → ℤ}

/-- Concatenate two paths at the common vertex. -/
theorem Run.append (p : Run v E i j n a) (q : Run v E j l k b) :
    Run v E i l (n+k) (a+v^n*b) := by
  induction p with
  | empty => simpa using q
  | @step i j l n a z edge _ ih =>
    rw [Nat.succ_add, pow_succ, show a+v*z+v^n*v*b = a+v*(z+v^n*b) by ring]
    exact .step edge (ih q)

/-- Recover a block with the prescribed low residue. -/
theorem telescope (digits : ∀ i j a, E i j a → D (c i+v*(a-c j)))
    (p : Run v E i j n a) : Code v D n (c i+v*a-v^n*c j) := by
  induction p with
  | empty => simpa using (Code.zero : Code v D 0 0)
  | @step i j l n a z edge _ ih =>
    rw [pow_succ, show c i+v*(a+v*z)-v^n*v*c l =
      c i+v*(a-c j)+v*(c j+v*z-v^n*c l) by ring]
    exact .put (digits _ _ _ edge) ih

/-- Every allowed carry has a bounded first digit and a legal
continuation. Difference paths need not respect this restriction. -/
structure Cover (v B : ℤ) (E : ι → ι → ℤ → Prop) (ok : ι → ℤ → Prop) : Prop where
  wide : 1 < |v|
  bound : 0 ≤ B
  full : ∀ i t, ok i t → ∃ j d m, E i j d ∧ |d| ≤ B ∧ t = d+v*m ∧ ok j m
  pair : ∀ (i j : ι) (t : ℤ), ∃ n l a, Run v E i l n a ∧ Run v E j l n (a+t)

variable {ok : ι → ℤ → Prop}

private theorem read (s : Cover v B E ok) (n : ℕ) (valid : ok i a) :
    ∃ j b m, Run v E i j n b ∧ a = b+v^n*m ∧ |b| ≤ (|v|^n-1)*B ∧ ok j m := by
  induction n generalizing i a with
  | zero => exact ⟨i,0,a,.empty _,by simp,by simp,valid⟩
  | succ n ih =>
    obtain ⟨j,d,x,hd,db,hx,next⟩ := s.full i a valid
    obtain ⟨l,t,m,w,rep,ab,good⟩ := ih next
    refine ⟨l,d+v*t,m,.step hd w,?_,?_,good⟩
    · rw [hx, rep, pow_succ]
      ring
    · have enough := le_mul_of_one_le_left s.bound (show 1 ≤ |v|-1 by have := s.wide; omega)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, pow_succ]
      linarith only [db, enough, mul_le_mul_of_nonneg_left ab (abs_nonneg v)]

private theorem system (s : Cover v B E ok) : DigitPack.System v (Run v E) ok := by
  refine ⟨fun {_ _ _ _ _ _ _} p q => p.append q, ?_, s.pair⟩
  intro _ n _ valid
  obtain ⟨j,t,m,w,eq,_⟩ := read s n valid
  exact ⟨j,t,m,w,eq⟩

/-- Simultaneously realize every allowed carry in a growing interval.
The allowed set can depend on the initial vertex and the low L digits. -/
theorem slice [Fintype ι] (s : Cover v B E ok) {L : ℕ} (root : ι)
    (stable : ∀ i t u, ok i t → ok i (t+v^L*u)) :
    ∃ k u j, ∀ (n : ℕ) (i : ι) (t : ℤ), ok i t → |t| ≤ |v|^n →
      Run v E i j (n+k) (t+v^n*u) := by
  classical
  let box := (Finset.univ : Finset ι) ×ˢ Finset.Icc (-(B+1)) (B+1)
  let S := box.filter fun x => ok x.1 x.2
  obtain ⟨k, _, u, j, batch⟩ := DigitPack.pack (system s) stable root S
    (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨k, v^L*u, j, fun n i t valid ht => ?_⟩
  obtain ⟨l,a,m,w,eq,ab,last⟩ := read s n valid
  have vp : 0 < |v| := lt_trans zero_lt_one s.wide
  have small : |m| ≤ B+1 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos vp n)
    rw [← abs_pow, ← abs_mul, ← show t-a = v^n*m by linarith only [eq]]
    rw [abs_pow]
    exact (abs_sub _ _).trans (by linarith only [ht, ab, s.bound])
  have mem : (l,m) ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (abs_le.mp small)⟩, last⟩
  rw [eq, add_assoc a, ← mul_add]
  exact w.append (batch (l,m) mem)

/-- With unrestricted carries recover a whole interval at each vertex. -/
theorem strip [Fintype ι] (s : Cover v B E (fun _ _ => True)) (root : ι) (zero : c root = 0)
    (rest : ∀ i, E i root 0)
    (digits : ∀ i j a, E i j a → D (c i+v*(a-c j))) :
    ∃ k : ℕ, ∃ u : ℤ, ∀ (n : ℕ) (i : ι) (t : ℤ), |t| ≤ |v|^n →
      Code v D (n+k) (c i+v*(v^n*u+t)) := by
  obtain ⟨k,u,l,batch⟩ := slice (L := 0) s root (by simp)
  refine ⟨k+1,u,fun n i t ht => ?_⟩
  have tail : Run v E l root 1 0 := by
    simpa using Run.step (v := v) (rest l) (Run.empty root)
  have all := (batch n i t trivial ht).append tail
  simpa [zero, Nat.add_assoc, add_comm t] using telescope digits all

end MatrixMortality.DigitBand
