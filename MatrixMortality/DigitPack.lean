import MatrixMortality.DigitWindow

/-!
# Clearing carries with an arbitrary initial vertex

The relation records the initial vertex, final vertex, length and
integer address of a path, least significant digit first. Pairwise
differences with a common terminal vertex suffice to pack a finite
set of offsets at one length, again with a common terminal vertex.
-/

namespace MatrixMortality.DigitPack

variable {ι : Type*} {v : ℤ} {W : ι → ι → ℕ → ℤ → Prop}

/-- An allowed carry can be read to any depth. The common terminal
vertex in the difference condition need not accept the same carries. -/
structure System (v : ℤ) (W : ι → ι → ℕ → ℤ → Prop) (allowed : ι → ℤ → Prop) : Prop where
  append : ∀ {i j l : ι} {n k : ℕ} {a b : ℤ},
    W i j n a → W j l k b → W i l (n+k) (a+v^n*b)
  read : ∀ (i : ι) (n : ℕ) (t : ℤ), allowed i t → ∃ j a m, W i j n a ∧ t = a+v^n*m
  pair : ∀ (i j : ι) (t : ℤ), ∃ n l a, W i l n a ∧ W j l n (a+t)

/-- Synchronize a finite list of vertex-carry pairs by a translation
that does not disturb the low residues. -/
theorem pack {allowed : ι → ℤ → Prop} {L : ℕ} (sys : System v W allowed)
    (stable : ∀ i t c, allowed i t → allowed i (t+v^L*c))
    (root : ι) (S : Finset (ι × ℤ)) (ok : ∀ x ∈ S, allowed x.1 x.2) :
    ∃ n ≥ L, ∃ c j, ∀ x ∈ S, W x.1 j n (x.2+v^L*c) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, 0, root, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨n, large, c, j, batch⟩ := ih (fun y hy => ok y (Finset.mem_insert_of_mem hy))
    have valid := stable x.1 x.2 c (ok x (Finset.mem_insert_self _ _))
    obtain ⟨i,b,m,hb,eq⟩ := sys.read _ n _ valid
    obtain ⟨k,l,a,u,w⟩ := sys.pair j i m
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le large
    refine ⟨L+r+k, by omega, c+v^r*a, l, fun y hy => ?_⟩
    rw [mul_add, ← mul_assoc, ← pow_add, ← add_assoc]
    rcases Finset.mem_insert.mp hy with same | old
    · rw [same, eq, add_assoc b, ← mul_add, add_comm m a]
      exact sys.append hb w
    · exact sys.append (batch y old) u

end MatrixMortality.DigitPack
