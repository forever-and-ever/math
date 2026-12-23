import MatrixMortality.TransitSieve

/-!
# Four adjustable crossings with an arbitrary tag multiplier

A mark at parameter r is a unit modulo r. A crossing changes
the parameter according to its mark and a fixed multiplier on
the level. Only an outgoing congruence may use a nontrivial power.
-/

namespace MatrixMortality.Volley

open PowerSlice Transit
open scoped NumberTheorySymbols

/-- Arithmetic of a fixed-row family. -/
structure Gear where
  /-- Tag modulus. -/
  L : ℕ
  pos : 0 < L
  four : 4 ∣ L
  /-- Positive tag multiplier. -/
  δ : ℕ
  unit : IsCoprime (δ : ℤ) (L : ℤ)
  /-- Base of the independently adjustable power. -/
  K : ℕ
  grows : 1 < K
  clean : ∀ n : ℕ, IsCoprime (n : ℤ) (L : ℤ) → IsCoprime (K : ℤ) (n : ℤ)
  /-- Numerator of the square multiplying the mark. -/
  u : Weight L
  /-- Denominator of that square. -/
  v : Weight L
  /-- Cost per unit of the input parameter for a negative step. -/
  cost : ℤ
  nonneg : 0 ≤ cost

namespace Gear

variable (g : Gear)

/-- A parameter at which the arithmetic is reversible. -/
structure Live (r : ℕ) : Prop where
  pos : 0 < r
  unit : IsCoprime (r : ℤ) (g.L : ℤ)

/-- All the data required by the positive word. -/
structure Shot (r : ℕ) (x : ℤ) (s : ℕ) (y e : ℤ) : Prop where
  here : g.Live r
  there : g.Live s
  sign : e*e = 1
  room : e = 1 ∨ g.cost*r < s
  tag : e*s ≡ (g.δ : ℤ)*r [ZMOD (g.L : ℤ)]
  aim : e*s ≡ x [ZMOD (r : ℤ)]
  power : ∀ t : ℕ, ∃ h : ℕ, t ≤ h ∧ r.totient ∣ h ∧
    g.v.val*y ≡ -e*(g.u.val*r)*(g.K : ℤ)^h [ZMOD (s : ℤ)]

/-- Closure of a set of supplied marks under the specified crossings. -/
def Fires (can : ℕ → ℤ → Prop) : Prop :=
  ∀ {r s : ℕ} {x y e : ℤ}, can r x → g.Shot r x s y e → can s y

theorem fourDiv : (4 : ℤ) ∣ (g.L : ℤ) := by exact_mod_cast g.four

theorem parity : (g.δ : ℤ) ≡ 1 [ZMOD 4] ∨ (g.δ : ℤ) ≡ -1 [ZMOD 4] := by
  have cop : g.δ.Coprime g.L := by simpa using g.unit
  have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) g.four)))
  unfold Int.ModEq
  omega

theorem square : (g.δ : ℤ)^2 ≡ 1 [ZMOD 4] := by
  rcases g.parity with plus | neg
  · simpa using plus.pow 2
  · simpa using neg.pow 2

variable {g} {r s : ℕ} {x y e : ℤ} {can : ℕ → ℤ → Prop}

theorem Live.odd (here : g.Live r) : Odd r := by
  have cop : r.Coprime g.L := by simpa using here.unit
  exact Nat.coprime_two_right.mp (cop.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) g.four))

theorem Live.next (here : g.Live r) (sp : 0 < s) {i : ℕ}
    (tag : (s : ℤ) ≡ (g.δ : ℤ)^i*r [ZMOD (g.L : ℤ)]) : g.Live s :=
  ⟨sp, coprimeOfMod tag.symm (g.unit.pow_left.mul_left here.unit)⟩

theorem neutral (here : g.Live r) (there : g.Live s) (sign : e*e = 1)
    (room : e = 1 ∨ g.cost*r < s) (tag : e*s ≡ (g.δ : ℤ)*r [ZMOD (g.L : ℤ)])
    (aim : e*s ≡ x [ZMOD (r : ℤ)])
    (mark : g.v.val*y ≡ -e*(g.u.val*r) [ZMOD (s : ℤ)]) :
    g.Shot r x s y e := by
  refine ⟨here, there, sign, room, tag, aim, ?_⟩
  intro t
  let h := r.totient*s.totient*t
  have pos := Nat.mul_pos (Nat.totient_pos.mpr here.pos) (Nat.totient_pos.mpr there.pos)
  have kh := period (g.clean _ there.unit) (h := h) (dvd_mul_of_dvd_left (dvd_mul_left ..) _)
  exact ⟨h, Nat.le_mul_of_pos_left _ pos, dvd_mul_of_dvd_left (dvd_mul_right ..) _,
    mark.trans (by simpa using (kh.mul_left (-e*(g.u.val*r))).symm)⟩

private theorem onward (fire : g.Fires can) (stock : can r x) (here : g.Live r)
    (there : g.Live s) (tag : (s : ℤ) ≡ (g.δ : ℤ)*r [ZMOD (g.L : ℤ)])
    (aim : (s : ℤ) ≡ x [ZMOD (r : ℤ)]) (mark : g.v.val*y ≡ -(g.u.val*r) [ZMOD (s : ℤ)]) :
    can s y :=
  fire stock (neutral (e := 1) here there (by decide) (.inl rfl)
    (by simpa using tag) (by simpa using aim) (by simpa using mark))

theorem Fires.aim (sieve : SquareSieve) (fire : g.Fires can) (stock : can r x)
    (here : g.Live r) (there : g.Live s) (xr : IsCoprime x (r : ℤ)) (ys : IsCoprime y (s : ℤ))
    (tag : (s : ℤ) ≡ (g.δ : ℤ)^4*r [ZMOD (g.L : ℤ)]) (same : J(x | r) = J(y | s)) :
    can s y := by
  have first := g.unit.mul_left here.unit
  have second := (g.unit.pow_left (m := 2)).mul_left here.unit
  have third := (g.unit.pow_left (m := 3)).mul_left here.unit
  have middle : (g.δ : ℤ)^2*r ≡ r [ZMOD 4] := by simpa using g.square.mul_right (r : ℤ)
  have finish : (s : ℤ) ≡ r [ZMOD 4] := by
    refine (tag.of_dvd g.fourDiv).trans ?_
    rw [show (g.δ : ℤ)^4 = ((g.δ : ℤ)^2)^2 by ring]
    simpa using (g.square.pow 2).mul_right (r : ℤ)
  have paired : (g.δ : ℤ)*r ≡ (g.δ : ℤ)^3*r [ZMOD 4] := by
    rw [pow_succ' _ 2, mul_assoc]
    exact middle.symm.mul_left _
  obtain ⟨A, B, C, ap, bp, cp, al, bl, cl, ar, cb, sc, cs, power⟩ :=
    weave sieve g.u g.v g.grows g.pos g.four here.pos there.pos here.unit there.unit
      finish.symm xr ys same first second third paired (middle.trans finish.symm)
      (Nat.totient_pos.mpr here.pos) 0
  have la : g.Live A := ⟨ap, coprimeOfMod al.symm first⟩
  have lb := here.next bp bl
  have lc := here.next cp cl
  have one : can A B := by
    refine fire stock (e := 1)
      ⟨here, la, by decide, .inl rfl, by simpa using al, by simpa using ar, ?_⟩
    intro t
    obtain ⟨h, high, dv, eq⟩ := power t
    exact ⟨h, high, dv, by simpa using eq⟩
  have ab : (B : ℤ) ≡ (g.δ : ℤ)*A [ZMOD (g.L : ℤ)] := by
    refine bl.trans ?_
    rw [sq, mul_assoc]
    exact al.symm.mul_left _
  have bc : (C : ℤ) ≡ (g.δ : ℤ)*B [ZMOD (g.L : ℤ)] := by
    refine cl.trans ?_
    rw [pow_succ' _ 2, mul_assoc]
    exact bl.symm.mul_left _
  have just : (s : ℤ) ≡ (g.δ : ℤ)*C [ZMOD (g.L : ℤ)] := by
    refine tag.trans ?_
    rw [pow_succ' _ 3, mul_assoc]
    exact cl.symm.mul_left _
  have two := onward fire one la lb ab (Int.ModEq.refl _) cb
  have three := onward fire two lb lc bc (Int.ModEq.refl _) sc
  exact onward fire three lc there just (Int.ModEq.refl _) cs.symm

end Gear

end MatrixMortality.Volley
