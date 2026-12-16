import MatrixMortality.ReturnPath

/-!
# From unrestricted mortality to paths and back

The input of the path test is the kernel point. The inductive base is the
image point, and the path length is the number of ordinary factors between
them. The two directions use the same matrix action, including high waits.
-/

namespace MatrixMortality.ReturnHinge

open scoped Matrix
open ReturnFamily

variable {q t d z x : ℚ} {s : Place q} {p : Hinge} {m n : ℕ}

private theorem not_separator (k : ℕ) : Equiv.swap 0 2 (k+1) ≠ 2 := by
  simpa only [Equiv.swap_apply_left] using
    (Equiv.swap (0 : ℕ) 2).injective.ne (Nat.succ_ne_zero k)

private theorem index_of (h : m ≠ 2) : ∃ k : ℕ, Equiv.swap 0 2 (k+1) = m := by
  have nz : Equiv.swap 0 2 m ≠ 0 := by
    simpa only [Equiv.swap_apply_right] using (Equiv.swap 0 2).injective.ne h
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero nz
  exact ⟨k,by rw [← Nat.succ_eq_add_one,← hk,Equiv.swap_apply_self]⟩

/-- A product of exactly n ordinary factors ending at this point. -/
def Arrives (p : Hinge) (n : ℕ) (z : ℚ) :=
  ∃ w : List ℕ, w.length = n ∧ ∃ a : ℚ, a ≠ 0 ∧
    wordProduct p.ordinary w *ᵥ p.point p.c = a • ray z

theorem Arrives.step (h : Arrives p n z) (cut : m ≠ 2) (u : Shot p m z x) :
    Arrives p (n+1) x := by
  obtain ⟨w,rfl,a,ha,line⟩ := h
  obtain ⟨k,hk⟩ := index_of cut
  obtain ⟨b,hb,shot⟩ := u
  refine ⟨k::w,rfl,a*b,mul_ne_zero ha hb,?_⟩
  rw [wordProduct_cons,← Matrix.mulVec_mulVec,line,Matrix.mulVec_smul,Hinge.ordinary,
    hk,shot,smul_smul]

theorem Path.arrives (w : Window p s t d) (h : Path p s t d n z) : Arrives p n z := by
  induction h with
  | stop => exact ⟨[],rfl,1,one_ne_zero,by rw [wordProduct_nil,Matrix.one_mulVec,one_smul,w.first]⟩
  | toggle _ ih => exact ih.step (by decide) (Window.toggleShot p _)
  | reset _ ih => exact ih.step (by decide) (w.resetShot _)
  | reflect nz _ ih => exact ih.step (by decide) (w.reflectShot nz)
  | late _ later _ shot ih => exact ih.step (by omega) shot

theorem Window.follow (w : Window p s t d) (xs : List ℕ) :
    ∃ z, Path p s t d xs.length z ∧ p.Inside s z ∧ ∃ a : ℚ, a ≠ 0 ∧
      wordProduct p.ordinary xs *ᵥ p.point p.c = a • ray z := by
  induction xs with
  | nil =>
    exact ⟨_,.stop,w.start,1,one_ne_zero,
      by rw [wordProduct_nil,Matrix.one_mulVec,one_smul,w.first]⟩
  | cons k xs ih =>
    obtain ⟨z,hz,inBox,a,ha,line⟩ := ih
    obtain ⟨y,⟨b,hb,shot⟩,inside,extend⟩ := w.route inBox (not_separator k)
    refine ⟨y,extend _ hz,inside,a*b,mul_ne_zero ha hb,?_⟩
    rw [wordProduct_cons,← Matrix.mulVec_mulVec,line,Matrix.mulVec_smul,Hinge.ordinary,
      shot,smul_smul]

private theorem same {a b : ℚ} (ha : a ≠ 0) (eq : a • ray x = b • ray z) : x=z := by
  have ht : a=b := by simpa [ray] using congrFun eq 1
  subst b
  exact mul_left_cancel₀ ha (by simpa [ray] using congrFun eq 0)

theorem Path.inside (w : Window p s t d) (h : Path p s t d n z) : p.Inside s z := by
  obtain ⟨xs,_,a,ha,line⟩ := h.arrives w
  obtain ⟨y,_,hy,b,_,eq⟩ := w.follow xs
  exact (same ha (line.symm.trans eq)).symm ▸ hy

namespace Window

theorem full (w : Window p s t d) : p.h*p.a^2*p.beta ≠ 0 :=
  mul_ne_zero (mul_ne_zero w.focus.slope (pow_ne_zero 2 w.focus.finite))
    (right_ne_zero_of_mul w.focus.trace)

theorem kernel (w : Window p s t d) (z : ℚ) :
    p.test p.k ⬝ᵥ ray z = 0 ↔ z = t+d*(1+p.a) := by
  have gap := sub_ne_zero.mpr w.focus.diff.symm
  have v := w.negative.2.ne
  have line : p.test p.k ⬝ᵥ ray z = (p.v*z-p.b-p.k)/(p.c-p.k) := by
    simp [Hinge.test,ray,dotProduct,Fin.sum_univ_succ]
    ring
  rw [line,div_eq_zero_iff]
  simp only [gap,or_false]
  rw [w.focus.kernel]
  constructor
  · intro eq
    exact mul_left_cancel₀ v (by linear_combination eq)
  · rintro rfl
    ring

/-- No bound, parity prescription or regular language restricts the original product. -/
theorem mortal (w : Window p s t d) :
    IsMortal (pairGenerator p.clock (p.enter*p.exitChart)) ↔
      ∃ n, Path p s t d n (t+d*(1+p.a)) := by
  rw [p.mortal_iff w.focus.diff w.full]
  constructor
  · rintro ⟨xs,h⟩
    obtain ⟨z,path,_,a,ha,line⟩ := w.follow xs
    have kill : p.test p.k ⬝ᵥ ray z = 0 := by
      simpa [bridgeScalar,line,dotProduct_smul,ha] using h
    exact ⟨_,(w.kernel z |>.mp kill) ▸ path⟩
  · rintro ⟨n,path⟩
    obtain ⟨xs,_,a,_,line⟩ := path.arrives w
    exact ⟨xs,by rw [bridgeScalar,line,dotProduct_smul,(w.kernel _).mpr rfl,smul_zero]⟩

end Window
end MatrixMortality.ReturnHinge
