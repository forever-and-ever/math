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

/-- A path can read any residue, and two paths can realize any
difference. The terminal vertex in the second condition is shared. -/
structure System (v : ℤ) (W : ι → ι → ℕ → ℤ → Prop) : Prop where
  append : ∀ {i j l : ι} {n k : ℕ} {a b : ℤ},
    W i j n a → W j l k b → W i l (n+k) (a+v^n*b)
  read : ∀ (i : ι) (n : ℕ) (t : ℤ), ∃ j a m, W i j n a ∧ t = a+v^n*m
  pair : ∀ (i j : ι) (t : ℤ), ∃ n l a, W i l n a ∧ W j l n (a+t)

/-- Synchronize any finite list of initial vertices and carries. -/
theorem pack (sys : System v W) (root : ι) (S : Finset (ι × ℤ)) :
    ∃ n c j, ∀ x ∈ S, W x.1 j n (c+x.2) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,root,by simp⟩
  | @insert x S _ ih =>
    obtain ⟨n,c,j,batch⟩ := ih
    obtain ⟨i,b,m,hb,eq⟩ := sys.read x.1 n (c+x.2)
    obtain ⟨k,l,a,u,w⟩ := sys.pair j i m
    refine ⟨n+k,c+v^n*a,l,fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with same | old
    · rw [same, add_right_comm, eq, add_assoc, add_comm (_*m), ← mul_add]
      exact sys.append hb w
    · rw [add_right_comm]
      exact sys.append (batch y old) u

end MatrixMortality.DigitPack
