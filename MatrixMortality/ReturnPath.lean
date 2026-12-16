import MatrixMortality.ReturnFault

/-!
# Ordinary paths through the cut

Retain the actual matrix action at high waits. The visible error is an
extra conclusion about those actions, not permission to insert arbitrary
letters with that error.
-/

namespace MatrixMortality.ReturnHinge

open scoped Matrix

variable {q t d z x y : ℚ} {s : Place q} {p : Hinge} {m n : ℕ}

/-- A finite, nonzero image at the stated wait. -/
def Shot (p : Hinge) (m : ℕ) (z y : ℚ) :=
  ∃ c : ℚ, c ≠ 0 ∧ p.letter m *ᵥ ray z = c • ray y

/-- The number of factors counts neither the opening nor the closing separator. -/
inductive Path (p : Hinge) (s : Place q) (t d : ℚ) : ℕ → ℚ → Prop where
  | stop : Path p s t d 0 (p.jump (t+d*(1-1/p.a)))
  | toggle {n : ℕ} {z : ℚ} (tail : Path p s t d n z) : Path p s t d (n+1) (p.v*z)
  | reset {n : ℕ} {z : ℚ} (tail : Path p s t d n z) : Path p s t d (n+1) (1+p.u*z)
  | reflect {n : ℕ} {x : ℚ} (nz : x ≠ 0) (tail : Path p s t d n (t+d*(1-1/x))) :
      Path p s t d (n+1) (p.jump (t+d*(1+(p.delta-x))))
  | late {n m : ℕ} {z y : ℚ} (tail : Path p s t d n z) (later : 4 ≤ m)
      (fault : Fault s y) (shot : Shot p m z (p.jump (t+d*(1+y)))) :
      Path p s t d (n+1) (p.jump (t+d*(1+y)))

namespace Window

theorem first (w : Window p s t d) :
    p.point p.c = ray (p.jump (t+d*(1-1/p.a))) := by
  have eq : p.b-p.h^2*p.b=1+p.h := by
    linear_combination (1+p.h)*w.intercept
  rw [w.focus.image]
  ext i
  fin_cases i <;> simp [Hinge.point,ray,Hinge.jump]
  linear_combination eq

theorem start (w : Window p s t d) : p.Inside s (p.jump (t+d*(1-1/p.a))) := by
  have inv := w.tuned.edgeInv.integral
  have mem : 1-1/p.a ∈ s.ring := by rw [one_div]; exact s.ring.sub_mem s.ring.one_mem inv
  exact w.jumpStep mem (by rw [one_div]; exact (Cap.one.sub w.narrow.right).relax (by norm_num))

theorem toggleShot (p : Hinge) (z : ℚ) : Shot p 0 z (p.v*z) := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [p.toggle,one_smul]
  ext i
  fin_cases i <;> simp [ray,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem resetShot (w : Window p s t d) (z : ℚ) : Shot p 1 z (1+p.u*z) := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [p.reset,w.intercept,one_smul]
  ext i
  fin_cases i <;> simp [ray,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Hinge.u,add_comm]

private theorem exit (w : Window p s t d) (y : ℚ) :
    p.h^2*(p.v*t-p.b+p.v*d)+p.b+p.h^2*(p.v*d)*y = p.jump (t+d*(1+y)) := by
  unfold Hinge.jump
  linear_combination (1+p.h)*w.intercept

theorem reflectShot (w : Window p s t d) (nz : x ≠ 0) :
    Shot p 3 (t+d*(1-1/x)) (p.jump (t+d*(1+(p.delta-x)))) := by
  have read : p.v*(t+d*(1-1/x))-p.b = p.v*t-p.b+p.v*d*(1-1/x) := by ring
  refine ⟨_,mul_ne_zero (pow_ne_zero 2 w.focus.trace) (w.focus.weight_ne nz),?_⟩
  rw [← w.exit,w.focus.action nz read 2]
  have h := frame_line (p.h^2*(p.v*t-p.b+p.v*d)+p.b) (p.h^2*(p.v*d)) 1
    (p.delta-x) one_ne_zero
  rw [div_one,one_smul] at h
  exact congrArg (_ • ·) h

private theorem long (w : Window p s t d) (h : p.Inside s z) (hn : 3 ≤ n) :
    ∃ y, Fault s y ∧ |y| < 16 ∧ Shot p (n+1) z (p.jump (t+d*(1+y))) := by
  obtain ⟨nz,size,near,line⟩ := w.near h
  let x := d/(t+d-z)
  have read : p.v*z-p.b = p.v*t-p.b+p.v*d*(1-1/x) := by
    linear_combination p.v * line
  obtain ⟨_,c,rfl,bound,hc,eq⟩ := w.focus.later w.narrow.stable
    (w.narrow.aperture w.focus size) nz read (n := n) (by omega)
  rw [w.exit] at eq
  refine ⟨_,?_,bound,c,hc,eq⟩
  rcases hn.eq_or_lt with rfl|later
  · exact near.fourth w.tuned w.focus
  · exact .inl (w.tuned.late w.focus near.integral later)

theorem route (w : Window p s t d) (h : p.Inside s z) (notCut : m ≠ 2) :
    ∃ y, Shot p m z y ∧ p.Inside s y ∧
      ∀ n, Path p s t d n z → Path p s t d (n+1) y := by
  match m with
  | 0 => exact ⟨_,toggleShot p z,w.toggleStep h,fun _ path => .toggle path⟩
  | 1 => exact ⟨_,w.resetShot z,w.resetStep h,fun _ path => .reset path⟩
  | 2 => exact (notCut rfl).elim
  | 3 =>
    obtain ⟨nz,size,near,line⟩ := w.near h
    let x := d/(t+d-z)
    have realTest : |1+(p.delta-x)| ≤ 17 :=
      (Cap.one.add (w.narrow.offset.sub size)).relax (by norm_num)
    have mem := s.ring.add_mem s.ring.one_mem
      (s.ring.sub_mem w.tuned.offset.integral near.integral)
    refine ⟨_,?_,w.jumpStep mem realTest,fun _ path => .reflect nz (line ▸ path)⟩
    nth_rw 1 [line]
    exact w.reflectShot nz
  | n+4 =>
    obtain ⟨y,fault,bound,shot⟩ := w.long h (n := n+3) (by omega)
    have mem := s.ring.add_mem s.ring.one_mem fault.hidden.integral
    have realTest : |1+y| ≤ 17 :=
      (Cap.one.add (show Cap y 16 from bound.le)).relax (by norm_num)
    exact ⟨_,shot,w.jumpStep mem realTest,fun _ path => .late path (by omega) fault shot⟩

end Window
end MatrixMortality.ReturnHinge
