import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exposing the two loosened Collatz moves

At every Euclidean subtraction replace one letter by a forward
product. Carry a real increasing coordinate that preserves integrality
at two and, as soon as the expanding slope contains a three, sends
the whole ternary integral ball into its unit shell.
-/

namespace MatrixMortality.AffineLadder

/-- Positive spellings, counting the expanding and contracting letters. -/
inductive Spell (a b : ℕ) : ℕ → ℕ → (ℚ → ℚ) → Prop
  | up : Spell a b 1 0 (fun x => a*x)
  | down : Spell a b 0 1 (fun x => (x-1)/b)
  | join {i j k l : ℕ} {f g : ℚ → ℚ} :
      Spell a b i k f → Spell a b j l g → Spell a b (i+j) (k+l) (g ∘ f)

/-- Has a presentation integral at p. -/
def Integral (p : ℤ) (x : ℚ) : Prop := ∃ n d : ℤ, ¬p ∣ d ∧ x*d = n

/-- Has a presentation with numerator and denominator both units at p. -/
def Live (p : ℤ) (x : ℚ) : Prop := ∃ n d : ℤ, ¬p ∣ d ∧ ¬p ∣ n ∧ x*d = n

/-- A successful exposure in coordinate h with both count columns. -/
structure Ladder (a b i j k l : ℕ) (h : ℚ → ℚ) : Prop where
  rising : StrictMono h
  even : ∀ x, Integral 2 x → Integral 2 (h x)
  odd : ∀ x, Integral 3 x → (0 < k ∨ Live 3 x) → Live 3 (h x)
  double : ∃ f, Spell a b i k f ∧ ∀ x, h (f x) = 2*h x
  cut : ∃ g, Spell a b j l g ∧ ∀ x, h (g x) = (h x-1)/3

variable {a b c u i j k l : ℕ} {h : ℚ → ℚ}

private theorem Spell.pull {p q r s : ℕ} {f g z : ℚ → ℚ}
    (hf : Spell a b p q f) (hg : Spell a b r s g)
    (ef : ∀ x, h (f x) = c * h x) (eg : ∀ x, h (g x) = (h x-1)/u)
    (w : Spell c u i j z) :
    ∃ t, Spell a b (i*p+j*r) (i*q+j*s) t ∧ ∀ x, h (t x) = z (h x) := by
  induction w with
  | up => simpa using (show ∃ t, Spell a b p q t ∧ ∀ x, h (t x) = c*h x from ⟨_, hf, ef⟩)
  | down =>
    simpa using (show ∃ t, Spell a b r s t ∧ ∀ x, h (t x) = (h x-1)/u from ⟨_, hg, eg⟩)
  | join _ _ left right =>
    obtain ⟨m, hm, em⟩ := left
    obtain ⟨n, hn, en⟩ := right
    refine ⟨n ∘ m, ?_, fun x => by simp only [Function.comp_apply, en, em]⟩
    simp only [add_mul, add_add_add_comm _ _ (_*r) (_*r), add_add_add_comm _ _ (_*s) (_*s)]
    exact hm.join hn

private def shift (a b : ℕ) (x : ℚ) : ℚ := ((a-b:ℚ)*x-1)/(a-1)

private theorem shift_up (ha : 1 < a) (hb : 1 < b) (x : ℚ) :
    shift (a*b) b (((a*b:ℕ)*x-1)/b) = a * shift (a*b) b x := by
  unfold shift
  have big : 1 < (a:ℚ)*b := one_lt_mul_of_lt_of_le
    (by exact_mod_cast ha) (by exact_mod_cast le_of_lt hb)
  push_cast
  field_simp [(sub_pos.mpr big).ne']
  ring

private theorem shift_down (ha : 1 < a) (hb : 1 < b) (x : ℚ) :
    shift (a*b) b ((x-1)/b) = (shift (a*b) b x-1)/b := by
  unfold shift
  have big : 1 < (a:ℚ)*b := one_lt_mul_of_lt_of_le
    (by exact_mod_cast ha) (by exact_mod_cast le_of_lt hb)
  push_cast
  field_simp [(sub_pos.mpr big).ne']
  ring

private theorem shift_mono (ha : 1 < a) (hb : 1 < b) : StrictMono (shift (a*b) b) := by
  have gt : (b:ℚ) < (↑(a*b:ℕ):ℚ) := by
    exact_mod_cast (show b < a*b by simpa using Nat.mul_lt_mul_of_pos_right ha (by omega : 0 < b))
  have big : (1:ℚ) < b := by exact_mod_cast hb
  intro x y lt
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (mul_lt_mul_of_pos_left lt (sub_pos.mpr gt)) _)
    (sub_pos.mpr (big.trans gt))

private theorem fraction {p n d : ℤ} {x : ℚ} (ha : 1 < a) (pr : Prime p)
    (pa : p ∣ (a:ℤ)) (pd : ¬p ∣ d) (rep : x*d = n) :
    ¬p ∣ ((a:ℤ)-1)*d ∧ shift a b x * ↑(((a:ℤ)-1)*d) = ↑(((a:ℤ)-b)*n-d) := by
  constructor
  · intro bad
    have dvd := (pr.dvd_mul.mp bad).resolve_right pd
    exact pr.not_dvd_one (by simpa using dvd_sub pa dvd)
  · have big : (1:ℚ) < a := by exact_mod_cast ha
    unfold shift
    push_cast
    rw [← rep]
    field_simp [(sub_pos.mpr big).ne']

private theorem shift_even {x : ℚ} (ha : 1 < a) (pa : 2 ∣ a) (hx : Integral 2 x) :
    Integral 2 (shift a b x) := by
  obtain ⟨n, d, hd, rep⟩ := hx
  obtain ⟨den, eq⟩ := fraction (b := b) ha (by decide : Prime (2:ℤ))
    (by exact_mod_cast pa) hd rep
  exact ⟨_, _, den, eq⟩

private theorem shift_odd {x : ℚ} (ha : 1 < a) (pa : 3 ∣ a) (pb : 3 ∣ b)
    (hx : Integral 3 x) : Live 3 (shift a b x) := by
  obtain ⟨n, d, hd, rep⟩ := hx
  have hp : (3:ℤ) ∣ a := by exact_mod_cast pa
  obtain ⟨den, eq⟩ := fraction (b := b) ha (by decide : Prime (3:ℤ)) hp hd rep
  refine ⟨_, _, den, fun bad => hd ?_, eq⟩
  have diff : (3:ℤ) ∣ (a:ℤ)-b := dvd_sub hp (by exact_mod_cast pb)
  simpa using dvd_sub (dvd_mul_of_dvd_left diff n) bad

private theorem enlargeUp (ha : 1 < a) (hb : 1 < b) (pa : 2 ∣ a) (pb : 3 ∣ b)
    (t : Ladder a b i j k l h) :
    Ladder (a*b) b i j (i+k) (j+l) (h ∘ shift (a*b) b) := by
  have big : 1 < a*b := one_lt_mul_of_lt_of_le ha hb.le
  have raised : Spell (a*b) b 1 1 (fun x => ((a*b:ℕ)*x-1)/b) := Spell.up.join Spell.down
  have pull := fun {p q f} (w : Spell a b p q f) =>
    Spell.pull raised Spell.down (shift_up ha hb) (shift_down ha hb) w
  refine ⟨t.rising.comp (shift_mono ha hb), fun _ hx =>
    t.even _ (shift_even big (dvd_mul_of_dvd_left pa _) hx), ?_, ?_, ?_⟩
  · intro x hx _
    have live := shift_odd big (dvd_mul_of_dvd_right pb _) pb hx
    apply t.odd _ _ (Or.inr live)
    obtain ⟨n, d, den, _, eq⟩ := live
    exact ⟨n, d, den, eq⟩
  · obtain ⟨f, w, eq⟩ := t.double
    obtain ⟨g, wg, eg⟩ := pull w
    exact ⟨g, by simpa using wg, fun x => by simp only [Function.comp_apply, eg, eq]⟩
  · obtain ⟨f, w, eq⟩ := t.cut
    obtain ⟨g, wg, eg⟩ := pull w
    exact ⟨g, by simpa using wg, fun x => by simp only [Function.comp_apply, eg, eq]⟩

private theorem enlargeDown (ha : 1 < a) (t : Ladder a b i j k l h) :
    Ladder a (a*b) (i+k) (j+l) k l h := by
  have lowered : Spell a (a*b) 1 1 (fun x => a*((x-1)/(a*b:ℕ))) := Spell.down.join Spell.up
  have eq : ∀ x : ℚ, id (a*((x-1)/(a*b:ℕ))) = (id x-1)/b := by
    intro x
    have pos : 0 < (a:ℚ) := by exact_mod_cast Nat.zero_lt_of_lt ha
    simp only [id, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ pos.ne']
  have pull := fun {p q f} (w : Spell a b p q f) =>
    Spell.pull (h := id) (c := a) Spell.up lowered (fun _ => rfl) eq w
  refine ⟨t.rising, t.even, t.odd, ?_, ?_⟩
  · obtain ⟨f, w, law⟩ := t.double
    obtain ⟨g, wg, eg⟩ := pull w
    exact ⟨g, by simpa using wg, fun x => by rw [show g x = f x from eg x, law]⟩
  · obtain ⟨f, w, law⟩ := t.cut
    obtain ⟨g, wg, eg⟩ := pull w
    exact ⟨g, by simpa using wg, fun x => by rw [show g x = f x from eg x, law]⟩

private theorem pivot (det : i*l = j*k+1) :
    (i ≤ k ∧ j ≤ l) ∨ (k ≤ i ∧ l ≤ j) ∨ (i = 1 ∧ j = 0 ∧ k = 0 ∧ l = 1) := by
  rcases le_or_gt i k with left | right
  · exact Or.inl ⟨left, le_of_not_gt fun bad => by
      have := Nat.mul_le_mul left bad.le
      rw [mul_comm k j] at this
      omega⟩
  rcases le_or_gt l j with lo | hi
  · exact Or.inr (Or.inl ⟨right.le, lo⟩)
  have bound := Nat.mul_le_mul (show k+1 ≤ i by omega) (show j+1 ≤ l by omega)
  rw [add_mul, mul_add, one_mul, mul_one, mul_comm k j] at bound
  have kj : k = 0 ∧ j = 0 := by omega
  rw [kj.1, mul_zero, zero_add] at det
  exact Or.inr (Or.inr ⟨Nat.eq_one_of_mul_eq_one_right det, kj.2, kj.1,
    Nat.eq_one_of_mul_eq_one_left det⟩)

private def base (l k : ℕ) := 2^l * 3^k

private theorem product (l k j i : ℕ) :
    base (l+j) (k+i) = base l k * base j i := by
  simp only [base, pow_add]
  ring

private theorem expose (det : i*l = j*k+1) :
    ∃ h, Ladder (base l k) (base j i) i j k l h := by
  induction size : i+j+k+l using Nat.strong_induction_on generalizing i j k l with
  | h n ih =>
    have ip : 0 < i := Nat.pos_of_mul_pos_right (by omega : 0 < i*l)
    have lp : 0 < l := Nat.pos_of_mul_pos_left (by omega : 0 < i*l)
    have bp : 3 ∣ base j i := dvd_mul_of_dvd_right (dvd_pow_self 3 ip.ne') _
    have large : 1 < base j i := lt_of_lt_of_le (by decide : 1 < 3)
      (Nat.le_of_dvd (by unfold base; positivity) bp)
    rcases pivot det with ⟨ik, jl⟩ | ⟨ki, lj⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have small : i*(l-j) = j*(k-i)+1 := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_comm j i]
        have := Nat.mul_le_mul_left j ik
        rw [mul_comm j i] at this
        omega
      obtain ⟨h, t⟩ := ih _ (by omega : i+j+(k-i)+(l-j) < n) small rfl
      have pow : 2 ∣ base (l-j) (k-i) := dvd_mul_of_dvd_left
        (dvd_pow_self 2 (show l-j ≠ 0 by intro eq; rw [eq, mul_zero] at small; omega)) _
      have big : 1 < base (l-j) (k-i) := Nat.le_of_dvd (by unfold base; positivity) pow
      have u := enlargeUp big large pow bp t
      rw [← product, Nat.sub_add_cancel ik, Nat.sub_add_cancel jl, Nat.add_sub_of_le ik,
        Nat.add_sub_of_le jl] at u
      exact ⟨_, u⟩
    · have small : (i-k)*l = (j-l)*k+1 := by
        rw [Nat.sub_mul, Nat.sub_mul, mul_comm l k]
        have := Nat.mul_le_mul_right k lj
        rw [mul_comm l k] at this
        omega
      obtain ⟨h, t⟩ := ih _ (by omega : i-k+(j-l)+k+l < n) small rfl
      have pow : 2 ∣ base l k := dvd_mul_of_dvd_left (dvd_pow_self 2 lp.ne') _
      have big : 1 < base l k := Nat.le_of_dvd (by unfold base; positivity) pow
      have u := enlargeDown big t
      rw [← product, Nat.add_sub_of_le ki, Nat.add_sub_of_le lj, Nat.sub_add_cancel ki,
        Nat.sub_add_cancel lj] at u
      exact ⟨_, u⟩
    · exact ⟨id, strictMono_id, fun _ hx => hx, fun _ _ h => h.resolve_left (by decide),
        ⟨_, Spell.up, fun x => by norm_num [base]⟩, ⟨_, Spell.down, fun x => by norm_num [base]⟩⟩

/-- A unimodular nonnegative slope basis gives forward words acting
in one increasing coordinate as doubling and subtracting one then
dividing by three. The count columns have determinant one. -/
theorem ladder (det : i*l = j*k+1) :
    ∃ h, Ladder (2^l*3^k) (2^j*3^i) i j k l h :=
  expose det

end MatrixMortality.AffineLadder
