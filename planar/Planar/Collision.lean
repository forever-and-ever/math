import Planar.Fifths

/-!
# The second guess

Suppose j zeros have been guessed. The remaining two lengths are u,v.
The first accepted digit forces u<v. The next forces v−u=u. Neither test
assumes an honest guess. The projections then test u=j.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {f j e u v : Nat}

/-- Possible bills from a successful fifths test. -/
def fifths (a b : Nat) : Flow := fork (t.paid .two a) (t.paid .three b)

private theorem projections (pf : 0 < f) (pj : 0 < j) :
    t.run (ray 127 (x f*x f-x f*y f j) (baseThree f j)) ⤳
      check (f=j) (t.fifths (f+j) (f+j+f)) := by
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have split := t.choice (s := 127) (A := x f*x f-x f*y f j) (by omega : 0 < f+f)
    unit 4 .twins .triple (by decide) (U := 4*pivot f j)
    (by simp (disch := omega) [mod_zero, pivot, x, y, zero_pow])
    (by unfold baseThree pivot y x; rw [pow_add]; ring)
  have pair := (t.port 127 4 0 131 1 (by decide) (by decide) (f := Key.twins.rest t.board)
    rfl (B := baseThree f j) (U := pivot f j) (V := 1-x f*x j)
    (by unfold baseThree pivot; ring)).thenDo (t.projectTwo pf pj)
  have triple := (t.port 127 4 0 137 0 (by decide) (by decide) (f := Key.triple.rest t.board)
    rfl (B := baseThree f j) (U := pivot f j) (V := baseThree f j) (by ring)).thenDo
      (t.projectThree pf pj)
  refine (split.thenDo (pair.fork triple)).thenDo ?_
  exact ⟨fun _ h => h.elim (fun p => ⟨p.1, .inl p.2⟩) (fun p => ⟨p.1, .inr p.2⟩),
    fun h => h.2.elim (fun p => .inl ⟨h.1, p⟩) (fun p => .inr ⟨h.1, p⟩)⟩

/-- The two lengths coincide after the internal test precisely when e=f. -/
def balance (f e j : Nat) := x e-x f+x f*x e-x f*(8*P^(f+j+e))

private theorem balanced (pf : 0 < f) (pe : 0 < e) (pj : 0 < j) :
    t.run (ray 127 (balance f e j) (period (f+j+e)-x e-balance f e j)) ⤳
      check (f=e) (check (f=j) (t.fifths (f+j) (f+j+e))) := by
  have unit : ¬P ∣ period (f+j+e)-x e-balance f e j := by
    simp (disch := omega) [mod_zero, period, balance, x, zero_pow, one_live]
  refine t.collide pf pe unit (-2) 2 (by decide) (by decide)
    (-2+2*x e-2*(8*P^(f+j+e))) 2 (by unfold balance x; ring) ?_ ?_ ?_
  · simp (disch := omega) [mod_zero, period, balance, x, zero_pow]
  · simp (disch := omega) [mod_zero, period, balance, x, zero_pow]
  · rintro rfl
    have cost : 8*P^(f+j+f) = y f j := by unfold y x; simp only [pow_add]; ring
    rw [show balance f f j=x f*x f-x f*y f j by unfold balance; rw [cost]; ring,
      show period (f+j+f)-x f-(x f*x f-x f*y f j) = baseThree f j by
        unfold period baseThree; rw [cost]; ring]
    exact t.projections pf pj

/-- Numerator remaining after the extra guess and normalization by two. -/
def residual (u v j : Nat) := -x u * period (v+j)+4*P^v

private theorem early (pf : 0 < f) (pe : 0 < e) (pj : 0 < j) :
    t.run (ray 113 (residual f (f+e) j)
      (period (f+e+j)+residual f (f+e) j)) ⤳
      check (f=e) (check (f=j) (t.fifths (f+j) (f+j+e))) := by
  have unit : ¬P ∣ period (f+e+j)+residual f (f+e) j := by
    simp (disch := omega) [mod_zero, period, residual, x, zero_pow, one_live]
  have eq : residual f (f+e) j=balance f e j-x e := by
    unfold residual balance period x
    rw [show f+e+j=f+j+e by omega, pow_add P f e]
    ring
  have lead := t.one (s := 113) (A := residual f (f+e) j) pf unit (-2) .test (by decide)
    (U := 2*balance f e j) (by simp (disch := omega) [mod_zero, balance, x, zero_pow])
    (by rw [eq, show f+e+j=f+j+e by omega]; unfold balance x period; ring)
  refine lead.thenDo (Routes.thenDo ?_ (t.balanced pf pe pj))
  exact t.port 113 2 0 127 (-2) (by decide) (by decide) rfl (by
    rw [eq, show f+e+j=f+j+e by omega]; ring)

theorem secondGuess (pu : 0 < u) (pv : 0 < v) (pj : 0 < j) :
    t.run (ray 113 (residual u v j) (period (v+j)+residual u v j)) ⤳
      check (u=j ∧ v=j+j) (t.fifths (u+j) (v+j)) := by
  have unit : ¬P ∣ period (v+j)+residual u v j := by
    simp (disch := omega) [mod_zero, period, residual, x, zero_pow, one_live]
  rcases lt_trichotomy u v with lt | rfl | gt
  · obtain ⟨e, eq⟩ := Nat.exists_eq_add_of_le lt.le
    have pe : 0 < e := by omega
    subst v
    refine (t.early pu pe pj).thenDo ?_
    rw [show u+e+j=u+j+e by omega]
    have iff : u=j ∧ u+e=j+j ↔ u=e ∧ u=j := by omega
    exact ⟨fun _ h => ⟨iff.mpr ⟨h.1, h.2.1⟩, h.2.2⟩,
      fun h => ⟨(iff.mp h.1).1, (iff.mp h.1).2, h.2⟩⟩
  · rw [failed (by omega : ¬(u=j ∧ u=j+j))]
    refine t.miss pu unit 2 (by decide) (D := -2*period (u+j)+4) ?_ ?_
    · unfold residual x
      ring
    · norm_num [mod_zero, period, residual, x, zero_pow pu.ne', zero_pow (by omega : u+j ≠ 0)]
  · rw [failed (by omega : ¬(u=j ∧ v=j+j))]
    refine t.miss pv unit 4 (by decide) (D := -2*P^(u-v)*period (v+j)+4) ?_ ?_
    · unfold residual x
      rw [factor gt.le]
      ring
    · simp (disch := omega) [mod_zero, period, residual, x, zero_pow]

end Planar.Sieve.Test
