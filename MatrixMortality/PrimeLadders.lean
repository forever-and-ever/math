import MatrixMortality.PacketSteering
import Mathlib.RingTheory.Coprime.Basic

/-!
# Two phases at one prime

In the second phase the physical line is scaled by the cofactor.
Alternating congruence classes of shifts then simulate single-prime
steps. On a seed path each turn pays the whole prime on the column.

Astra 6.3, elicited by @eternalism_4eva.
-/

namespace MatrixMortality.PrimeLadders

open PrimeDepth PacketSteering

section Words

/-- Travel in time order. A turn changes which shifts are available. -/
def read (s q : ℤ) (h : Bool → ℤ) : Bool → ℤ × ℤ → List Bool → ℤ × ℤ
  | _, z, [] => z
  | i, z, false :: w => read s q h i (upper s z) w
  | i, z, true :: w => read s q h (!i) (gap q (h i) z) w

/-- The physical column at a phase boundary, before primitive reduction. -/
def chart (r : ℤ) (i : Bool) (z : ℤ × ℤ) : ℤ × ℤ :=
  if i then (r*z.1,z.2) else z

/-- Phase at the end of the word. -/
def finish : Bool → List Bool → Bool
  | i, [] => i
  | i, false :: w => finish i w
  | i, true :: w => finish (!i) w

variable {s q r H : ℤ} {h : Bool → ℤ}

private theorem shifts (s q : ℤ) (h : Bool → ℤ) (i : Bool) (n : ℕ)
    (z : ℤ × ℤ) (w : List Bool) :
    read s q h i z (List.replicate n false ++ w) = read s q h i (upper (s*n) z) w := by
  induction n generalizing z with
  | zero => simp [upper]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, read, ih]
    have merge : upper (s*n) (upper s z) = upper (s*((n+1 : ℕ) : ℤ)) z :=
      Prod.ext (by simp only [upper, Nat.cast_succ]; ring) rfl
    rw [merge]

/-- A complete alternating word lifts with no extra turns. Each passage
from the scaled chart back to the first one contributes a factor r. -/
theorem liftWord (pos : 0 < r) (start : ∃ j : ℕ, h false = H+s*j)
    (other : ∃ j : ℕ, r*h true = H+s*j) (w : List Bool) (i t : Bool) (z : ℤ × ℤ) (n : ℕ) :
    ∃ v : List Bool, ∃ k : ℕ, v.count true = w.count true ∧
      read s (q*r) (fun _ => H) t (r^n • chart r i z) v =
        r^k • chart r (finish i w) (read s q h i z w) := by
  induction w generalizing i t z n with
  | nil => exact ⟨[],n,rfl,rfl⟩
  | cons letter w ih =>
    cases letter with
    | false =>
      obtain ⟨v,k,len,eq⟩ := ih i t (upper s z) n
      let m := if i then r.toNat else 1
      have step : upper (s*m) (r^n • chart r i z) = r^n • chart r i (upper s z) := by
        cases i <;> refine Prod.ext ?_ rfl <;>
          simp [m, upper, chart, Int.toNat_of_nonneg pos.le] <;> ring
      refine ⟨List.replicate m false ++ v,k,by simp [List.count_replicate,len],?_⟩
      rw [shifts, step, eq, finish, read]
    | true =>
      let m := if i then n+1 else n
      obtain ⟨v,k,len,eq⟩ := ih (!i) (!t) (gap q (h i) z) m
      have next : ∃ j : ℕ, gap (q*r) (H+s*j) (r^n • chart r i z) =
          r^m • chart r (!i) (gap q (h i) z) := by
        cases i with
        | false =>
          obtain ⟨j,hj⟩ := start
          refine ⟨j,Prod.ext ?_ ?_⟩
          · simp [chart, gap, m]; ring
          · simp [chart, gap, m, hj]; ring
        | true =>
          obtain ⟨j,hj⟩ := other
          refine ⟨j,Prod.ext ?_ ?_⟩
          · simp [chart, gap, m, pow_succ]; ring
          · simp [chart, gap, m, pow_succ, ← hj]; ring
      obtain ⟨j,hj⟩ := next
      refine ⟨List.replicate j false ++ true :: v,k,by simp [List.count_replicate,len],?_⟩
      rw [shifts, read, show ∀ u, gap (q*r) H (upper (s*j) u) = gap (q*r) (H+s*j) u from
        fun u => Prod.ext rfl (by simp only [gap, upper]; ring), hj, finish, read]
      exact eq

/-- Consecutive coordinates with a prescribed quotient class. -/
inductive Ladder (s q : ℤ) (h : Bool → ℤ) :
    Bool → ℤ × ℤ → ℕ → ℤ × ℤ → Prop
  | stop (i z) : Ladder s q h i z 0 z
  | turn {i : Bool} {a b c : ℤ} {n : ℕ} {z : ℤ × ℤ} (j : ℕ)
      (edge : a + (h i + s*j)*b = q*c)
      (tail : Ladder s q h (!i) (b,c) n z) : Ladder s q h i (a,b) (n+1) z

/-- The raw word on a ladder scales by q at every turn. -/
theorem Ladder.spell {i : Bool} {u z : ℤ × ℤ} {n : ℕ} (path : Ladder s q h i u n z)
    (d : ℤ) : ∃ w : List Bool, w.count true = n ∧ read s q h i (d • u) w = (d*q^n) • z := by
  induction path generalizing d with
  | stop i u => exact ⟨[], rfl, by simp [read]⟩
  | @turn i a b c n z j edge _ ih =>
    obtain ⟨w,len,eq⟩ := ih (d*q)
    have step : gap q (h i) (upper (s*j) (d • (a,b))) = (d*q) • (b,c) := by
      refine Prod.ext ?_ ?_
      · simp [gap,upper]; ring
      · simp [gap,upper]
        linear_combination d * edge
    refine ⟨List.replicate j false ++ true :: w,by simp [List.count_replicate,len],?_⟩
    rw [shifts, read, step, eq, pow_succ', ← mul_assoc]

end Words

section Seam

variable {R : Type*} [CommRing R]

private theorem clear {e q a b c x : R} (prim : IsCoprime a b) (edge : q*c = a+x*b)
    (short : ¬ e ∣ x) (deep : e ∣ a) : (¬ e ∣ b) ∧ ¬ e ∣ c := by
  have free := prim.of_isCoprime_of_dvd_left deep
  refine ⟨fun hb => short ((free.isUnit_of_dvd hb).dvd),fun hc => ?_⟩
  have div := dvd_sub (dvd_mul_of_dvd_right hc q) deep
  rw [edge, add_sub_cancel_left] at div
  exact short (free.dvd_of_dvd_mul_right div)

/-- At each step prime take e one power higher than the common part
of step and shift. Somewhere among four entries two adjacent pivots
avoid that power, even if every other entry is a nonunit. -/
theorem pivots {e q a b c d x y : R} (first : IsCoprime a b) (second : IsCoprime b c)
    (left : q*c = a+x*b) (right : q*d = b+y*c) (hx : ¬ e ∣ x) (hy : ¬ e ∣ y) :
    ((¬ e ∣ a) ∧ ¬ e ∣ b) ∨ ((¬ e ∣ b) ∧ ¬ e ∣ c) ∨ ((¬ e ∣ c) ∧ ¬ e ∣ d) := by
  by_cases ha : e ∣ a
  · exact .inr (.inl (clear first left hx ha))
  by_cases hb : e ∣ b
  · exact .inr (.inr (clear second right hy hb))
  exact .inl ⟨ha,hb⟩

/-- Two adjacent middle entries dividing g locally suffice to splice
columns matching the model modulo s*g. -/
theorem splice {s g q a b c d x y : R} (left : b ∣ g) (right : c ∣ g)
    (first : s*g ∣ q*c-a-x*b) (second : s*g ∣ q*d-b-y*c) :
    ∃ j k : R, a+(x+s*j)*b = q*c ∧ b+(y+s*k)*c = q*d := by
  obtain ⟨j,hj⟩ := (mul_dvd_mul_left s left).trans first
  obtain ⟨k,hk⟩ := (mul_dvd_mul_left s right).trans second
  exact ⟨j,k,by linear_combination -hj,by linear_combination -hk⟩

/-- The price after a row and a turn, and both entries when using
the inverse shifts. No division is needed to test these identities. -/
theorem steering {u v w z : R} (det : u*z-v*w = 1) (x q t : R) :
    u*((w*x+z)+(u*x+v)) = (u+w)*(u*x+v)+1 ∧
    u*(z*t-w*q) = t-w*(u*q-v*t) := by
  exact ⟨by linear_combination det, by linear_combination t * det⟩

/-- Trading a large last digit v for a smaller prime P leaves
the same signed error at the other scale. -/
theorem transfer {a d s j u v q b g P : R} (row : g*P = a+s*d*j)
    (hit : d*u*q-b = g*P*v) (e : R) :
    d*(u*q-v*(e+s*j)) = b-v*(d*e-a) := by
  linear_combination hit + v * row

end Seam

end MatrixMortality.PrimeLadders
