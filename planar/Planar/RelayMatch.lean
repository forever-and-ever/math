import Planar.RelayScore

/-!
# Reading the score without side tests

Integrality of the unused suffix follows from the terminal column.
Consequently a rational equality between two labelled pulses forces
both their gaps and their digits, even at a reflected face.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {c : Clock} {s t : Cursor} {n k target i j : Nat}
  {d e : Int} {a b u v x y : Rat}

private theorem digits (h : Low c.z x d) (l : Low c.z x e)
    (small : |d| < 100) (tiny : |e| < 100) : d = e := by
  obtain ⟨r, hd⟩ := h
  obtain ⟨s, he⟩ := l
  have line : ((d-e : Int) : R) = c.z*(s-r) := Subtype.ext <| by
    push_cast
    linear_combination he - hd
  have div : pole^1 ∣ ((d-e : Int) : R) := by
    rw [pow_one, line]
    exact dvd_mul_of_dvd_left c.low _
  obtain ⟨m, eq⟩ := integral_dvd div
  have hx := abs_lt.mp small
  have hy := abs_lt.mp tiny
  have same : d-e = 51859*m := eq
  omega

private theorem not_late (h : Low c.z v d) (l : Low c.z u e)
    (den : Low c.z b 1) (endAt : Low c.z y 1) (nz : d ≠ 0) (small : |d| < 100)
    (eq : c.Z^k*v/b = c.Z^j*u/y) : j ≤ k := by
  by_contra! later
  have hit := (div_eq_div_iff (low_ne den) (low_ne endAt)).mp eq
  have split : c.Z^j = c.Z^k*c.Z^(j-k) := by rw [← pow_add, Nat.add_sub_of_le later.le]
  rw [split, mul_assoc, mul_assoc, mul_assoc] at hit
  have line : v*y = c.Z^(j-k)*(u*b) :=
    mul_left_cancel₀ (pow_ne_zero k c.nz) (by simpa only [mul_assoc] using hit)
  have left : Low c.z (v*y) d := by simpa using low_mul h endAt
  have right : Low c.z (v*y) 0 := by
    rw [line]
    exact low_delay (low_mul l den) (Nat.sub_pos_of_lt later)
  exact nz (digits left right small (by decide))

private theorem agree (h : Low c.z v d) (l : Low c.z u e)
    (den : Low c.z b 1) (endAt : Low c.z y 1) (nz : d ≠ 0) (small : |d| < 100)
    (unit : e = 1 ∨ e = -1) (eq : c.Z^k*v/b = c.Z^j*u/y) :
    k = j ∧ d = e ∧ v/b = u/y := by
  have le := not_late h l den endAt nz small eq
  have tiny : |e| < 100 := by rcases unit with rfl | rfl <;> decide
  have ge := not_late l h endAt den (by omega) tiny eq.symm
  obtain rfl := le.antisymm ge
  have hit := (div_eq_div_iff (low_ne den) (low_ne endAt)).mp eq
  rw [mul_assoc, mul_assoc] at hit
  have val := mul_left_cancel₀ (pow_ne_zero _ c.nz) hit
  have first : Low c.z (v*y) d := by simpa using low_mul h endAt
  have other : Low c.z (v*y) e := by rw [val]; simpa using low_mul l den
  exact ⟨rfl, digits first other small tiny, (div_eq_div_iff (low_ne den) (low_ne endAt)).mpr val⟩

private theorem advance (h : Low c.z v d) (l : Low c.z x 0)
    (den : Low c.z b 1) (endAt : Low c.z y 1) (nz : d ≠ 0) (small : |d| < 100)
    (eq : c.Z^k*v/b = c.Z^j*x/y) :
    j < k ∧ c.Z^(k-j)*v/b = x/y := by
  have le := not_late h l den endAt nz small eq
  have cut : c.Z^(k-j)*v/b = x/y := by
    refine mul_left_cancel₀ (pow_ne_zero j c.nz) ?_
    rw [← mul_div_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le le, ← mul_div_assoc, eq]
  refine ⟨lt_of_le_of_ne le ?_, cut⟩
  intro same
  rw [same, Nat.sub_self, pow_zero, one_mul] at cut
  have val := (div_eq_div_iff (low_ne den) (low_ne endAt)).mp cut
  have left : Low c.z (v*y) d := by simpa using low_mul h endAt
  have right : Low c.z (v*y) 0 := by rw [val]; simpa using low_mul l den
  exact nz (digits left right small (by decide))

/-- At a face we have either a matching pulse, an earlier silent end,
an earlier anticipation or the exact final column. -/
def Sight (g : Scale) (c : Clock) (target : Nat) (s : Cursor)
    (n k : Nat) (d : Int) (v b : Rat) :=
  (∃ t, Strike g s k d t ∧ ∃ l < n, trace g c target t l ((v-d*b)/b)) ∨
  (∃ j < k, Rest s j ∧ trace g c target (.band .reflection) n (c.Z^(k-j)*v/b)) ∨
  (s = .rise ∧ ∃ j < k, Eligible g (j+beat) ∧
    trace g c target (.band .reflection) n ((c.Z^(k-j)*v-c.Z^beat*b)/b)) ∨
  (s = .negative 0 ∧ k = target ∧ d = -1 ∧ 0 < n)

private theorem unpay (den : Low c.z b 1) (endAt : Low c.z y 1)
    (eq : v/b = (u*y+x)/y) : (v-u*b)/b = x/y := by
  have eb := low_ne den
  have ey := low_ne endAt
  refine (div_eq_div_iff eb ey).mpr ?_
  linear_combination (div_eq_div_iff eb ey).mp eq

theorem Track.sight (path : Track g c target s i a y) (pos : 0 < target)
    (le : i ≤ n) (h : Low c.z v d) (den : Low c.z b 1) (nz : d ≠ 0) (small : |d| < 100)
    (eq : c.Z^k*v/b = (face s a y).1/(face s a y).2) :
    Sight g c target s n k d v b := by
  cases path with
  | stop =>
    have left : Low c.z (-1) (-1) := low_neg (low_one c)
    have line : c.Z^k*v/b = c.Z^target*(-1)/c.echo target := by
      rw [mul_neg_one]; exact eq
    obtain ⟨same, digit, _⟩ := agree h left den (c.echo_low pos) nz small (.inr rfl) line
    exact .inr (.inr (.inr ⟨rfl, same, digit, le⟩))
  | @pulse _ j e t l x y _ _ hit faceEq tail =>
    obtain ⟨start, endAt⟩ := tail.low pos
    have act : Low c.z (e*y+x) e := by
      simpa only [mul_one] using low_more (low_mul (low_literal c e) endAt) start
    rw [faceEq] at eq
    obtain ⟨rfl, rfl, same⟩ := agree h act den endAt nz small hit.1 eq
    exact .inl ⟨t, hit, l, le, l, le_rfl, x, y, tail, unpay den endAt same⟩
  | @wait _ j l x y _ _ pause faceEq tail =>
    obtain ⟨start, endAt⟩ := tail.low pos
    rw [faceEq] at eq
    obtain ⟨short, same⟩ := advance h start den endAt nz small eq
    exact .inr (.inl ⟨j, short, pause, l, by omega, x, y, tail, same⟩)
  | @rise j l x y valid tail =>
    obtain ⟨start, endAt⟩ := tail.low pos
    have early := low_more (low_delay endAt (by decide : 0 < beat)) start
    obtain ⟨short, same⟩ := advance (j := j) h early den endAt nz small eq
    exact .inr (.inr (.inl ⟨rfl, j, short, valid, l, by omega, x, y, tail,
      unpay den endAt same⟩))

end Planar.Relay
