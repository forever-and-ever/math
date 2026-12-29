import Mathlib.Data.Int.ModEq
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# The residual carry at radix ±2/3

The state (y,t) means that the carry is y plus the previous mark t.
On odd inputs the two possible moves depend on this extra bit.
The target is a carry congruent to three modulo four at a prescribed
time. For the negative radix we propagate small sets of bad residues
backwards until two consecutive sets force a divisibility invariant.
-/

namespace MatrixMortality.SwitchCarry

/-- Can the carry end at 3 modulo 4 after exactly n steps? -/
def Ends (d : ℤ) : ℕ → ℤ → Bool → Prop
  | 0, y, t => (y + if t then 1 else 0) % 4 = 3
  | n+1, y, t =>
    let z := d*(y/2)
    if y % 2 = 0 then Ends d n z t
    else Ends d n z true ∨ Ends d n (if t then z+d else z) false

private theorem positive (n : ℕ) : Ends 3 n 3 false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Ends]
    exact Or.inr ih

private def locked (n : ℕ) (y : ℤ) : Prop :=
  ¬Ends (-3) n y false ∧ ¬Ends (-3) n y true

private theorem step {n : ℕ} {y : ℤ} (bad : ¬Ends (-3) (n+1) y false) :
    if y % 2 = 0 then ¬Ends (-3) n (-3*(y/2)) false else locked n (-3*(y/2)) := by
  rw [Ends] at bad
  split
  next even => simpa only [even, if_true] using bad
  next odd =>
    simp only [odd, if_false, Bool.false_eq_true, not_or] at bad
    exact bad.symm

private theorem both {n : ℕ} {y : ℤ} (bad : locked (n+1) y) :
    locked n (-3*(y/2)) ∧ (y % 2 ≠ 0 → ¬Ends (-3) n (-3*(y/2)+(-3)) false) := by
  have right := bad.2
  rw [Ends] at right
  have left := step bad.1
  by_cases even : y % 2 = 0
  · simp only [even, if_true] at left right
    exact ⟨⟨left,right⟩,fun h => (h even).elim⟩
  simp only [even, if_false, if_true, not_or] at left right
  exact ⟨left,fun _ => right.2⟩

-- The table stores (-3)^n times the input, avoiding modular inverses.
private def rows : ℕ → List ℤ × List ℤ
  | 0 => ([0,1,2],[0,1])
  | n+1 =>
    let a := (rows n).1
    let h := (rows n).2
    let m : ℤ := 2^n*4
    let k : ℤ := (-3)^(n+1)
    let even (x : ℤ) := 2*x
    let odd (x : ℤ) := (2*x+k) % (2*m)
    (a.map even ++ h.map odd,
      h.map even ++ (h.filter fun x => decide ((x+k) % m ∈ a)).map odd)

private def code (n : ℕ) (y : ℤ) := ((-3)^n*y) % (2^n*4)

private theorem advance (n : ℕ) (y : ℤ) :
    code (n+1) y = if y % 2 = 0 then 2*code n (-3*(y/2))
      else (2*code n (-3*(y/2))+(-3)^(n+1)) % (2*(2^n*4)) := by
  let v := (-3 : ℤ)^n * (-3*(y/2))
  have mul := Int.ModEq.mul_left' (c := 2) (show v ≡ code n (-3*(y/2)) [ZMOD 2^n*4] from
    (Int.emod_emod v _).symm)
  have modulus : (2 : ℤ)^(n+1)*4 = 2*(2^n*4) := by ring
  split
  next even =>
    have line : (-3 : ℤ)^(n+1)*y = 2*v := by
      dsimp [v]
      calc
        _ = (-3 : ℤ)^(n+1)*(2*(y/2)) := by congr 1; omega
        _ = _ := by ring
    unfold code
    rw [modulus, line, Int.mul_emod_mul_of_pos _ _ (by decide : (0 : ℤ) < 2)]
  next odd =>
    have line : (-3 : ℤ)^(n+1)*y = 2*v+(-3)^(n+1) := by
      dsimp [v]
      calc
        _ = (-3 : ℤ)^(n+1)*(2*(y/2)+1) := by congr 1; omega
        _ = _ := by ring
    rw [code, modulus, line]
    exact mul.add_right _

private theorem cover (n : ℕ) (y : ℤ) :
    (¬Ends (-3) n y false → code n y ∈ (rows n).1) ∧
    (locked n y → code n y ∈ (rows n).2) := by
  induction n generalizing y with
  | zero =>
    simp only [code,pow_zero,one_mul,rows,locked,Ends,List.mem_cons,List.not_mem_nil]
    simp only [if_false,if_true,Bool.false_eq_true]
    omega
  | succ n ih =>
    have prev := ih (-3*(y/2))
    rw [advance, rows]
    constructor
    · intro bad
      have pred := step bad
      split
      next even =>
        rw [if_pos even] at pred
        exact List.mem_append_left _ (List.mem_map_of_mem (prev.1 pred))
      next odd =>
        rw [if_neg odd] at pred
        exact List.mem_append_right _ (List.mem_map_of_mem (prev.2 pred))
    · intro bad
      obtain ⟨hard,miss⟩ := both bad
      split
      next even =>
        exact List.mem_append_left _ (List.mem_map_of_mem (prev.2 hard))
      next odd =>
        have row := (ih _).1 (miss odd)
        have key : (code n (-3*(y/2))+(-3)^(n+1)) % (2^n*4) = code n (-3*(y/2)+(-3)) := by
          unfold code
          rw [Int.emod_add_emod, pow_succ (-3 : ℤ), mul_add]
        refine List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
          ⟨prev.2 hard,decide_eq_true ?_⟩))
        exact key.symm ▸ row

private theorem base : (∀ n ∈ List.range 16, 2 ≤ n → code n 2 ∉ (rows n).1) ∧
    (∀ x ∈ (rows 14).2, x % 4 = 0) ∧ (∀ x ∈ (rows 15).2, x % 8 = 0) := by
  decide +kernel

private theorem divisibility (n : ℕ) (start : 14 ≤ n) :
    (∀ y, locked n y → y % 4 = 0) ∧ (∀ y, locked (n+1) y → y % 8 = 0) := by
  induction n, start using Nat.le_induction with
  | base =>
    constructor
    · intro y bad
      have small := base.2.1 _ ((cover _ _).2 bad)
      unfold code at small
      omega
    · intro y bad
      have small := base.2.2 _ ((cover _ _).2 bad)
      unfold code at small
      omega
  | succ n _ ih =>
    constructor
    · intro y bad
      have small := ih.2 y bad
      omega
    · intro y bad
      obtain ⟨prev,miss⟩ := both bad
      have small := ih.2 _ prev
      by_cases even : y % 2 = 0
      · omega
      have next := step (miss even)
      rw [if_neg (by omega)] at next
      have impossible := ih.1 _ next
      omega

private theorem negative (n : ℕ) (room : 2 ≤ n) : Ends (-3) n 2 false := by
  by_contra bad
  by_cases short : n < 16
  · exact base.1 n (List.mem_range.mpr short) room ((cover _ _).1 bad)
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1+1 := ⟨n-2,by omega⟩
  have first : ¬Ends (-3) (k+1) (-3) false := step bad
  have second : locked k 6 := step first
  have impossible := (divisibility k (by omega)).1 _ second
  omega

/-- The four contributions to a high digit. A free ordinary one
requires both marks off. A forward swap requires both marks on. -/
inductive Chain (R : ℚ) : ℕ → Bool → ℚ → Prop
  | stop {x : ℤ} {t} : x % 4 = 3 → Chain R 0 t x
  | blank {n t x} : Chain R n false x → Chain R (n+1) t (R*x)
  | digit {n x} : Chain R n false x → Chain R (n+1) false (1+R*x)
  | mark {n t x} : Chain R n true x → Chain R (n+1) t (1-R+R*x)
  | pay {n x} : Chain R n true x → Chain R (n+1) true (2-R+R*x)

private theorem reconstruct {d : ℤ} {R : ℚ} (scale : R*d = 2)
    (n : ℕ) (y : ℤ) (t : Bool) (win : Ends d n y t) :
    Chain R n t ((y : ℚ) + if t then 1 else 0) := by
  induction n generalizing y t with
  | zero =>
    have done := Chain.stop (R := R) (t := t) (x := y + if t then 1 else 0) win
    cases t <;> simpa using done
  | succ n ih =>
    let k : ℤ := y/2
    let z := d*k
    have scaled : R*z = 2*(k : ℚ) := by
      dsimp only [z]
      rw [Int.cast_mul, ← mul_assoc, scale]
    rw [Ends] at win
    split at win
    next even =>
      have eq : (y : ℚ) = 2*(k : ℚ) := by exact_mod_cast (show y = 2*k by dsimp [k]; omega)
      cases t
      · have tail : Chain R n false z := by simpa using ih z false win
        simpa [scaled, eq] using Chain.blank (t := false) tail
      · have tail : Chain R n true (z+1 : ℚ) := ih z true win
        rw [if_pos rfl, eq, show 2*(k : ℚ)+1 = 1-R+R*(z+1) by rw [mul_add,scaled]; ring]
        exact Chain.mark tail
    next odd =>
      have eq : (y : ℚ) = 2*(k : ℚ)+1 := by
        exact_mod_cast (show y = 2*k+1 by dsimp [k]; omega)
      rcases win with on | off
      · have tail : Chain R n true (z+1 : ℚ) := ih z true on
        cases t
        · rw [if_neg (by decide), add_zero, eq,
            show 2*(k : ℚ)+1 = 1-R+R*(z+1) by rw [mul_add,scaled]; ring]
          exact Chain.mark tail
        · rw [if_pos rfl, eq,
            show 2*(k : ℚ)+1+1 = 2-R+R*(z+1) by rw [mul_add,scaled]; ring]
          exact Chain.pay tail
      cases t
      · have tail : Chain R n false z := by simpa using ih z false off
        simpa [eq,scaled,add_comm] using Chain.digit tail
      · have tail : Chain R n false ((z+d : ℤ) : ℚ) := by simpa using ih (z+d) false off
        rw [if_pos rfl, eq, show 2*(k : ℚ)+1+1 = R*((z+d : ℤ) : ℚ) by
          rw [Int.cast_add,mul_add,scaled,scale]; ring]
        exact Chain.blank tail

/-- With the first digit blank, the carry 2 becomes d. From there
every positive remaining length works, for either sign of the radix. -/
theorem escape (d : ℤ) (sign : d = 3 ∨ d = -3) (R : ℚ) (scale : R*d = 2)
    (n : ℕ) (room : 1 ≤ n) : Chain R n false d := by
  have win : Ends d n d false := by
    rcases sign with rfl | rfl
    · exact positive n
    exact negative (n+1) (by omega)
  simpa using reconstruct scale n d false win

end MatrixMortality.SwitchCarry
