import MatrixMortality.ReturnBudget

/-!
# Four protected digits beyond a guard

A stray write can reach a guard twenty places away. To follow it
there with the five-digit parser, four more places are needed. Only
nonnegativity and a uniform bound are required on those places.
-/

namespace MatrixMortality.ReturnHinge

/-- A nonnegative prefix of length n and a bounded, integral remainder. -/
inductive Shelter {q : ℚ} (s : Place q) (B : ℕ) : ℕ → ℚ → Prop where
  | rest {x : ℚ} (mem : x ∈ s.ring) (size : |x| ≤ 2*B) : Shelter s B 0 x
  | next {d : ℤ} {x : ℚ} {n : ℕ} (low : 0 ≤ d) (cap : d.natAbs ≤ B)
      (tail : Shelter s B n x) : Shelter s B (n+1) (d+q^7*x)

variable {q x y : ℚ} {s : Place q} {g : Dial q}
  {B C n m : ℕ} {d : ℤ} {ds : List ℤ}

theorem Dial.Fit.fade (f : g.Fit s) : |q^7| ≤ 1/2 := by
  have bound := (Cap.pow f.small 7).relax (show (1/2:ℚ)^7 ≤ 1/2 by norm_num)
  exact bound

theorem Dial.Fit.digit_bound (f : g.Fit s) (cap : d.natAbs ≤ B)
    (tail : |x| ≤ 2*B) : |d+q^7*x| ≤ 2*B :=
  (Cap.add (int_cap cap) (Cap.mul f.fade tail)).relax (by linarith)

namespace Shelter

theorem split (a : Shelter s B (n+1) x) :
    ∃ (d : ℤ) (y : ℚ), 0 ≤ d ∧ d.natAbs ≤ B ∧ Shelter s B n y ∧ x = d+q^7*y := by
  cases a with
  | next l h t => exact ⟨_,_,l,h,t,rfl⟩

theorem integral (a : Shelter s B n x) : x ∈ s.ring := by
  induction a with
  | rest mem => exact mem
  | next _ _ _ ih => exact s.ring.add_mem (s.cast _) (s.ring.mul_mem (s.ring.pow_mem s.small 7) ih)

theorem size (a : Shelter s B n x) (f : g.Fit s) : |x| ≤ 2*B := by
  induction a with
  | rest _ cap => exact cap
  | next _ cap _ ih => exact f.digit_bound cap ih

theorem relax (a : Shelter s B n x) (le : B ≤ C) : Shelter s C n x := by
  induction a with
  | rest mem cap =>
    exact .rest mem (cap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)))
  | next low cap _ ih => exact .next low (cap.trans le) ih

theorem lower (a : Shelter s B n x) (f : g.Fit s) (le : m ≤ n) : Shelter s B m x := by
  induction m generalizing n x with
  | zero => exact .rest a.integral (a.size f)
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨_,_,l,h,t,rfl⟩ := a.split
      exact .next l h (ih t (by omega))

theorem add (a : Shelter s B n x) (b : Shelter s C n y) : Shelter s (B+C) n (x+y) := by
  induction a generalizing y with
  | rest mem cap =>
    cases b with
    | rest loc lim =>
      exact .rest (s.ring.add_mem mem loc) ((Cap.add cap lim).relax (by push_cast; linarith))
  | @next d x n low cap _ ih =>
    obtain ⟨e,z,l,h,t,rfl⟩ := b.split
    have bound := (Int.natAbs_add_le d e).trans (Nat.add_le_add cap h)
    rw [show (d+q^7*x)+(e+q^7*z) = (↑(d+e):ℚ)+q^7*(x+z) by push_cast; ring]
    exact .next (add_nonneg low l) bound (ih t)

theorem prepend (a : Shelter s B n x) (l : 0 ≤ d) (cap : d.natAbs ≤ B)
    (f : g.Fit s) : Shelter s B n (d+q^7*x) :=
  (Shelter.next l cap a).lower f (Nat.le_succ _)

theorem stripe (a : Shelter s B n x) (f : g.Fit s)
    (digits : ∀ e ∈ ds, 0 ≤ e ∧ e.natAbs ≤ B) : Shelter s B n (pack q ds x) := by
  induction ds with
  | nil => exact a
  | cons e es ih =>
    have h := List.forall_mem_cons.mp digits
    exact (ih h.2).prepend h.1.1 h.1.2 f

end Shelter

theorem pack_append (q : ℚ) (l r : List ℤ) (x : ℚ) :
    pack q (l++r) x = pack q l (pack q r x) := by
  induction l with
  | nil => rfl
  | cons d ds ih => rw [List.cons_append,pack,ih,pack]

theorem pack_lift (q : ℚ) (l : List ℤ) (x y : ℚ) :
    pack q l x + pack q (List.replicate l.length 1) y =
      pack q (l.map (·+1)) (x+y) := by
  induction l with
  | nil => rfl
  | cons d ds ih =>
    rw [List.length_cons,List.replicate_succ,List.map_cons,pack,pack,pack,← ih]
    push_cast
    ring

/-- Peeling at most twenty places exposes four more protected digits. -/
def Coat {q : ℚ} (g : Dial q) (s : Place q) (C : ℕ) :=
  ∀ k ≤ 20, ∃ y, Shelter s C 4 y ∧ g.mask = pack q (List.replicate k 1) y

theorem coat_of_prefix (f : g.Fit s) (one : 1 ≤ C)
    (tail : Shelter s C 4 x) (line : g.mask = pack q (List.replicate 20 1) x) :
    Coat g s C := by
  intro k le
  have rest : ∀ e ∈ List.replicate (20-k) (1:ℤ), 0 ≤ e ∧ e.natAbs ≤ C := by
    intro e h
    rw [(List.mem_replicate.mp h).2]
    exact ⟨by decide,one⟩
  refine ⟨_,tail.stripe f rest,?_⟩
  rw [← pack_append,← List.replicate_add,Nat.add_sub_of_le le,line]

theorem Coat.lift (a : Coat g s C) (short : ds.length ≤ 20) (back : Shelter s B 4 x) :
    ∃ y, Shelter s (B+C) 4 y ∧ pack q ds x + g.mask = pack q (ds.map (·+1)) y := by
  obtain ⟨z,tail,line⟩ := a _ short
  exact ⟨_,back.add tail,by rw [line,pack_lift]⟩

end MatrixMortality.ReturnHinge
