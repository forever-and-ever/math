import Planar.Base
import Mathlib.Tactic.Ring

/-!
# Guarded projective maps

In a successful word the second coordinate stays a unit at the coding prime.
A deletion checks a residue. A change of coordinates has lower left entry
divisible by the prime and both diagonal entries units. Neither can repair an
earlier error. Products act in application order throughout this compiler.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- An integer matrix with no route back to the local region. -/
structure Pipe where
  /-- Physical integer matrix. -/
  mat : IntMatrix2
  invertible : mat.Nonsingular
  back : ∀ {v}, v.Nonzero → LocalAt codingPrime (mat.cast.apply v) → LocalAt codingPrime v

namespace Pipe

/-- Action on a rational representative of a line. -/
def act (f : Pipe) := f.mat.cast.apply

theorem nz (f : Pipe) {v : Vec2} (h : v.Nonzero) : (f.act v).Nonzero :=
  Matrix2.apply_nonzero (IntMatrix2.cast_nonsingular f.invertible) h

theorem congruent (f : Pipe) {v w : Vec2} (h : SameLine v w) :
    SameLine (f.act v) (f.act w) := h.apply _

/-- Read a residue and shift by one base position. -/
def cut (g : Int) : Pipe where
  mat := deletion codingPrime g
  invertible := by
    simp [IntMatrix2.Nonsingular, IntMatrix2.det, deletion]
    decide
  back nz live := local_of_deletion_local g (by decide) nz live

/-- First apply f, then g. -/
def chain (f g : Pipe) : Pipe where
  mat := g.mat.mul f.mat
  invertible := by
    rw [IntMatrix2.Nonsingular, IntMatrix2.det_mul]
    exact mul_ne_zero g.invertible f.invertible
  back nz live := by
    rw [IntMatrix2.cast_mul, Matrix2.apply_mul] at live
    exact f.back nz (g.back (f.nz nz) live)

theorem chain_act (f g : Pipe) (v : Vec2) : (f.chain g).act v = g.act (f.act v) := by
  simp only [chain, act, IntMatrix2.cast_mul, Matrix2.apply_mul]

theorem follow {f g : Pipe} {v w u : Vec2} (h : SameLine (f.act v) w)
    (k : SameLine (g.act w) u) : SameLine ((f.chain g).act v) u := by
  rw [chain_act]
  exact (g.congruent h).trans k

private theorem change_back {a b c d : Int} (ha : ¬ P ∣ a)
    {v : Vec2} (nz : v.Nonzero)
    (live : LocalAt codingPrime ((⟨a, b, P*c, d⟩ : IntMatrix2).cast.apply v))
    (det : a*d-b*(P*c) ≠ 0) : LocalAt codingPrime v := by
  obtain ⟨_, x, y, hy, eq⟩ := live
  let inv := (⟨d, -b, -(P*c), a⟩ : IntMatrix2).cast
  have right : inv.apply (integerVector x y) = integerVector (d*x-b*y) (a*y-P*c*x) := by
    simp only [inv, integerVector, IntMatrix2.cast, Matrix2.apply]
    push_cast
    congr 1 <;> ring
  have left : inv.apply ((⟨a, b, P*c, d⟩ : IntMatrix2).cast.apply v) =
      Vec2.scale ((a*d-b*(P*c) : Int) : Rat) v := by
    simp only [inv, IntMatrix2.cast, Matrix2.apply, Vec2.scale]
    push_cast
    congr 1 <;> ring
  have safe : ¬P ∣ a*y-P*c*x := by
    intro bad
    have hit : P ∣ a*y := (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_right P c) x)).mp bad
    exact hy ((codingPrime_isPrime.int_dvd_mul hit).resolve_left ha)
  have scaled := eq.apply inv
  rw [left, right] at scaled
  have same : SameLine (Vec2.scale ((a*d-b*(P*c) : Int) : Rat) v) v :=
    ⟨_, by exact_mod_cast det, rfl⟩
  exact LocalAt.of_sameLine (local_integerVector safe) nz (same.symm.trans scaled)

/-- The unguarded frame y ↦ (ay+b)/(pcy+d). -/
def change (a b c d : Int) (ha : ¬P ∣ a) (hd : ¬P ∣ d) : Pipe :=
  have det : a*d-b*(P*c) ≠ 0 := by
    intro h
    have hit : P ∣ a*d := (sub_eq_zero.mp h).symm ▸ dvd_mul_of_dvd_right (dvd_mul_right P c) b
    exact hd ((codingPrime_isPrime.int_dvd_mul hit).resolve_left ha)
  ⟨⟨a, b, P*c, d⟩, det, fun nz live => change_back ha nz live det⟩

theorem change_act {a b c d : Int} (ha : ¬P ∣ a) (hd : ¬P ∣ d) (x y : Int) :
    (change a b c d ha hd).act (integerVector x y) =
      integerVector (a*x+b*y) (P*c*x+d*y) := by
  simp [change, act, IntMatrix2.cast, integerVector, Matrix2.apply]

theorem cut_act (g x y : Int) :
    (cut g).act (integerVector x y) = integerVector (x-g*y) (P*y) :=
  deletion_apply_integerVector codingPrime g x y

/-- Consecutive digit checks followed by one fixed transformation. -/
def read : List Int → Pipe → Pipe
  | [], tail => tail
  | d::ds, tail => (cut d).chain (read ds tail)

end Pipe

theorem scaled {s : Int} (hs : s ≠ 0) {x y u v : Int} (hx : x = s*u) (hy : y = s*v) :
    SameLine (integerVector x y) (integerVector u v) := by
  refine ⟨s, by exact_mod_cast hs, ?_⟩
  simp [hx, hy, integerVector, Vec2.scale]

/-- A certified next digit of a local projective point. -/
def Sees (v : Vec2) (g : Int) : Prop :=
  ∃ x y : Int, ¬P ∣ y ∧ P ∣ x-g*y ∧ SameLine v (integerVector x y)

theorem Sees.live {v : Vec2} {g : Int} (h : Sees v g) : LocalAt codingPrime v := by
  obtain ⟨x, y, hy, _, eq⟩ := h
  have nz := integerVector_nonzero_of_denominator hy (numerator := x)
  refine ⟨?_, x, y, hy, eq⟩
  obtain ⟨c, hc, rfl⟩ := eq
  exact Vec2.scale_nonzero hc nz

theorem Sees.same {v w : Vec2} {g : Int} (h : Sees v g) (eq : SameLine w v) : Sees w g := by
  obtain ⟨x, y, hy, d, r⟩ := h
  exact ⟨x, y, hy, d, eq.trans r⟩

theorem Sees.cut {v : Vec2} {g t : Int} (h : Sees v g) :
    LocalAt codingPrime ((Pipe.cut t).act v) ↔ P ∣ g-t := by
  have nz := h.live.1
  obtain ⟨x, y, hy, d, r⟩ := h
  refine (deletion_local_iff_dvd codingPrime_isPrime t nz hy r).trans ?_
  rw [← dvd_sub_left d, show x - t*y - (x - g*y) = (g-t)*y by ring]
  exact ⟨fun h => (codingPrime_isPrime.int_dvd_mul h).resolve_right hy,
    fun h => dvd_mul_of_dvd_left h y⟩

theorem Sees.digit {v : Vec2} {a b : Int} (sa : Sees v a) (sb : Sees v b) : P ∣ a-b :=
  sa.cut.mp (sb.cut.mpr (by rw [sub_self]; exact dvd_zero _))

end Planar.Sieve
