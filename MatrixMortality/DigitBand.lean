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

private theorem Run.append (p : Run v E i j n a) (q : Run v E j l k b) :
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

/-- All residues are available with bounded edge labels; arbitrary
differences are attainable by paths with the same length and end. -/
structure Cover (v B : ℤ) (E : ι → ι → ℤ → Prop) : Prop where
  wide : 1 < |v|
  bound : 0 ≤ B
  full : ∀ i t, ∃ j d m, E i j d ∧ |d| ≤ B ∧ t = d+v*m
  pair : ∀ (i j : ι) (t : ℤ), ∃ n l a, Run v E i l n a ∧ Run v E j l n (a+t)

private theorem read (s : Cover v B E) (i : ι) (n : ℕ) (t : ℤ) :
    ∃ j a m, Run v E i j n a ∧ t = a+v^n*m ∧ |a| ≤ (|v|^n-1)*B := by
  induction n generalizing i t with
  | zero => exact ⟨i,0,t,.empty _,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨j,d,x,hd,db,hx⟩ := s.full i t
    obtain ⟨l,a,m,w,rep,ab⟩ := ih j x
    refine ⟨l,d+v*a,m,.step hd w,?_,?_⟩
    · rw [hx, rep, pow_succ]
      ring
    · have enough := le_mul_of_one_le_left s.bound (show 1 ≤ |v|-1 by have := s.wide; omega)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, pow_succ]
      linarith only [db, enough, mul_le_mul_of_nonneg_left ab (abs_nonneg v)]

private theorem system (s : Cover v B E) : DigitPack.System v (Run v E) := by
  refine ⟨fun {_ _ _ _ _ _ _} p q => p.append q, ?_, s.pair⟩
  intro i n a
  obtain ⟨j,b,m,w,eq,_⟩ := read s i n a
  exact ⟨j,b,m,w,eq⟩

private theorem carry (s : Cover v B E) (i : ι) (n : ℕ) (t : ℤ) (ht : |t| ≤ |v|^n) :
    ∃ j a m, Run v E i j n a ∧ t = a+v^n*m ∧ |m| ≤ B+1 := by
  obtain ⟨j,a,m,w,eq,ab⟩ := read s i n t
  have vp : 0 < |v| := lt_trans zero_lt_one s.wide
  refine ⟨j,a,m,w,eq,le_of_mul_le_mul_left ?_ (pow_pos vp n)⟩
  rw [← abs_pow, ← abs_mul, ← show t-a = v^n*m by linarith only [eq]]
  rw [abs_pow]
  exact (abs_sub _ _).trans (by linarith only [ht, ab, s.bound])

/-- At one fixed extra cost every vertex admits a whole interval.
The offset of the interval is the same for every vertex. -/
theorem strip [Fintype ι] (s : Cover v B E) (root : ι) (zero : c root = 0)
    (rest : ∀ i, E i root 0)
    (digits : ∀ i j a, E i j a → D (c i+v*(a-c j))) :
    ∃ k : ℕ, ∃ u : ℤ, ∀ (n : ℕ) (i : ι) (t : ℤ), |t| ≤ |v|^n →
      Code v D (n+k) (c i+v*(v^n*u+t)) := by
  classical
  let S := (Finset.univ : Finset ι) ×ˢ Finset.Icc (-(B+1)) (B+1)
  obtain ⟨k,u,l,batch⟩ := DigitPack.pack (system s) root S
  refine ⟨k+1,u,fun n i t ht => ?_⟩
  obtain ⟨j,a,m,w,eq,bound⟩ := carry s i n t ht
  have mem : (j,m) ∈ S := Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (abs_le.mp bound)⟩
  have tail : Run v E l root 1 0 := by
    simpa using Run.step (v := v) (rest l) (Run.empty root)
  have all := (w.append (batch (j,m) mem)).append tail
  have val : v^n*u+t = a+v^n*(u+m) := by rw [eq]; ring
  simpa [zero, Nat.add_assoc, val] using telescope digits all

end MatrixMortality.DigitBand
