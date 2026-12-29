import MatrixMortality.NegativeHalf
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Reading an affine word from both ends

With i multiplications by s and j divisions after subtracting one,
the input x and output y satisfy s^i x = t^j y + E. Appending either
letter updates the offset E. At s = −2, t = 3, reversing a suffix in
the coordinate (2y+1)/3 interchanges the two bases.
-/

namespace MatrixMortality.TwinCuts

/-- The offset of a word with prescribed counts, built in time order. -/
inductive Strip (s t : ℤ) : ℕ → ℕ → ℤ → Prop
  | empty : Strip s t 0 0 0
  | scale {i j u} : Strip s t i j u → Strip s t (i+1) j (s*u)
  | peel {i j u} : Strip s t i j u → Strip s t i (j+1) (u+t^j)

variable {s t E F M N : ℤ} {i j d e k P Q : ℕ}

/-- A rational walk in the inverse alphabet. -/
inductive Path (x : ℚ) : ℕ → ℕ → ℚ → Prop
  | nil : Path x 0 0 x
  | double {i j y} : Path x i j y → Path x (i+1) j (-2*y)
  | divide {i j y} : Path x i j y → Path x i (j+1) ((y-1)/3)

theorem Strip.path (word : Strip (-2) 3 i j E) {x y : ℚ}
    (hit : (-2)^i*x = 3^j*y + E) : Path x i j y := by
  induction word generalizing y with
  | empty =>
    have eq : x = y := by simpa using hit
    exact eq ▸ Path.nil
  | @scale i j u _ ih =>
    have eq : (-2)^i*x = 3^j*(y/(-2)) + u := by
      push_cast at hit
      rw [pow_succ] at hit
      linarith only [hit]
    simpa only [show -2 * (y/(-2)) = y by ring] using (ih eq).double
  | @peel i j u _ ih =>
    have eq : (-2)^i*x = 3^j*(3*y+1) + u := by
      push_cast at hit
      rw [pow_succ] at hit
      linarith only [hit]
    simpa using (ih eq).divide

/-- Integral endpoints force every negative halving to be legal in reverse. -/
theorem Strip.reverse (word : Strip (-2) 3 i j E) {x y : ℤ}
    (hit : (-2)^i*x = 3^j*y + E) {z : ℤ} {n : ℕ}
    (past : NegativeHalf.Walk z n y) : NegativeHalf.Walk z (n+(i+j)) x := by
  induction word generalizing n y with
  | empty =>
    have eq : x = y := by simpa using hit
    simpa [eq] using past
  | @scale i j u _ ih =>
    have odd : (3:ℤ)^j ≡ 1 [ZMOD 2] := by
      simpa only [one_pow] using (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow j
    have even : y ≡ 0 [ZMOD 2] := by
      have eq : (3:ℤ)^j*y = -2*((-2)^i*x-u) := by
        rw [pow_succ] at hit
        linarith only [hit]
      have hy := odd.mul_right y
      rw [eq, one_mul] at hy
      exact hy.symm.trans (Int.modEq_zero_iff_dvd.mpr ⟨u-(-2)^i*x, by ring⟩)
    obtain ⟨a, ha⟩ := Int.modEq_zero_iff_dvd.mp even
    have step : NegativeHalf.Walk z (n+1) (-a) := by
      refine .half ?_
      rwa [show -2 * -a = y by rw [ha]; ring]
    have eq : (-2)^i*x = 3^j*(-a) + u := by
      rw [pow_succ, ha] at hit
      linarith only [hit]
    simpa only [show n+1+(i+j) = n+(i+1+j) by omega] using ih eq step
  | @peel i j u _ ih =>
    have eq : (-2)^i*x = 3^j*(3*y+1) + u := by
      rw [pow_succ] at hit
      linarith only [hit]
    simpa only [show n+1+(i+j) = n+(i+(j+1)) by omega] using ih eq past.grow

/-- Insert either letter at the start of the word. -/
theorem Strip.prepend (word : Strip s t i j E) :
    Strip s t (i+1) j E ∧ Strip s t i (j+1) (s^i+t*E) := by
  induction word with
  | empty =>
    exact ⟨by simpa using (Strip.empty (s := s) (t := t)).scale,
      by simpa using (Strip.empty (s := s) (t := t)).peel⟩
  | @scale i j u _ ih =>
    refine ⟨ih.1.scale, ?_⟩
    rw [show s^(i+1)+t*(s*u) = s*(s^i+t*u) by ring]
    exact ih.2.scale
  | @peel i j u _ ih =>
    refine ⟨ih.1.peel, ?_⟩
    rw [show s^i+t*(u+t^j) = s^i+t*u+t^(j+1) by ring]
    exact ih.2.peel

/-- Signed diagram value, with one extra unit on each side of the rectangle. -/
def Ink (P Q : ℕ) (M : ℤ) : Prop :=
  ∃ (i j : ℕ) (u : ℤ), P = i+1 ∧ Q = j+1 ∧ Strip (-2) 3 i j u ∧ M = 3^j-2*u

theorem Ink.one : Ink 1 1 1 :=
  ⟨0, 0, 0, rfl, rfl, .empty, by decide⟩

private theorem wider (h : Ink P Q M) : Ink (P+1) Q M := by
  obtain ⟨i, j, u, rfl, rfl, word, rfl⟩ := h
  exact ⟨i+1, j, u, rfl, rfl, word.prepend.1, rfl⟩

private theorem taller (h : Ink P Q M) : Ink P (Q+1) M := by
  obtain ⟨i, j, u, rfl, rfl, word, rfl⟩ := h
  exact ⟨i, j+1, _, rfl, rfl, word.peel, by ring⟩

theorem Ink.relax {p q : ℕ} (h : Ink p q M) (width : p ≤ P) (height : q ≤ Q) :
    Ink P Q M := by
  induction height with
  | refl =>
    induction width with
    | refl => exact h
    | step _ ih => exact wider ih
  | step _ ih => exact taller ih

theorem Ink.row (h : Ink P Q M) : Ink P (Q+1) ((-2)^P+3*M) := by
  obtain ⟨i, j, u, rfl, rfl, word, rfl⟩ := h
  exact ⟨i, j+1, _, rfl, rfl, word.prepend.2, by ring⟩

theorem Ink.column (h : Ink P Q M) : Ink (P+1) Q (3^Q+(-2)*M) := by
  obtain ⟨i, j, u, rfl, rfl, word, rfl⟩ := h
  exact ⟨i+1, j, _, rfl, rfl, word.scale, by ring⟩

theorem Ink.rows (h : Ink P Q M) (r : Strip (-2) 3 d j E) :
    Ink (P+d) (Q+j) ((-2)^P*E+3^j*M) := by
  induction r generalizing P Q M with
  | empty => simpa using h
  | @scale d j u _ ih =>
    rw [show P+(d+1) = P+1+d by omega,
      show (-2:ℤ)^P*(-2*u) = (-2)^(P+1)*u by ring]
    exact ih (wider h)
  | @peel d j u _ ih =>
    rw [show Q+(j+1) = Q+1+j by omega, show (-2:ℤ)^P*(u+3^j)+3^(j+1)*M =
      (-2)^P*u+3^j*((-2)^P+3*M) by ring]
    exact ih h.row

theorem Ink.columns (h : Ink P Q M) (c : Strip 3 (-2) e k F) :
    Ink (P+k) (Q+e) (3^Q*F+(-2)^k*M) := by
  induction c generalizing P Q M with
  | empty => simpa using h
  | @scale e k u _ ih =>
    rw [show Q+(e+1) = Q+1+e by omega, show (3:ℤ)^Q*(3*u) = 3^(Q+1)*u by ring]
    exact ih (taller h)
  | @peel e k u _ ih =>
    rw [show P+(k+1) = P+1+k by omega, show (3:ℤ)^Q*(u+(-2)^k)+(-2)^(k+1)*M =
      3^Q*u+(-2)^k*(3^Q+(-2)*M) by ring]
    exact ih h.column

/-- Both strips can be restored at once without guessing the intermediate diagram. -/
theorem Ink.join (h : Ink P Q M) (r : Strip (-2) 3 d j E) (c : Strip 3 (-2) e k F)
    (sum : N = (-2)^(P+k)*E+3^(Q+j)*F+3^j*(-2)^k*M) :
    Ink (P+(d+k)) (Q+(e+j)) N := by
  rw [show P+(d+k) = P+k+d by omega, show Q+(e+j) = Q+e+j by omega,
    sum, show (-2:ℤ)^(P+k)*E+3^(Q+j)*F+3^j*(-2)^k*M =
      (-2)^(P+k)*E+3^j*(3^Q*F+(-2)^k*M) by ring]
  exact (h.columns c).rows r

theorem Ink.spell (h : Ink P Q M) (width : P ≤ i+1) (height : Q ≤ j+1) :
    ∃ u : ℤ, Strip (-2) 3 i j u ∧ M = 3^j-2*u := by
  obtain ⟨a, b, u, w, t, word, eq⟩ := h.relax width height
  obtain rfl := Nat.succ.inj w
  obtain rfl := Nat.succ.inj t
  exact ⟨u, word, eq⟩

end MatrixMortality.TwinCuts
