import Planar.Drum

/-!
# The label register

Each neutral beat appends a digit in base 25. UVH writes 6 and VHU
writes 15. Seven bits describe a residue test, ten a destination. The
closing UV completes the label without the final factor of six, so
the label at entry is read in six times the register.
-/

namespace Planar.Drum
open Mortality

/-- Binary digits in base 25, least significant digit last. -/
def bits : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => 25*bits k (n/2)+(6+9*(n%2))

theorem bits_lt (k n : Nat) : bits k n < 25^k := by
  induction k generalizing n with
  | zero => simp [bits]
  | succ k ih =>
    rw [bits,pow_succ]
    have := ih (n/2)
    omega

theorem bits_inj {k n m : Nat} (hn : n<2^k) (hm : m<2^k) (eq : bits k n=bits k m) :
    n=m := by
  induction k generalizing n m with
  | zero => simp only [pow_zero] at hn hm; omega
  | succ k ih =>
    rw [bits,bits] at eq
    rw [pow_succ] at hn hm
    have same := ih (n := n/2) (m := m/2) (by omega) (by omega) (by omega)
    omega

/-- The source or destination label with its closing digit. -/
def card (s : Nat) := 25*bits 10 s+6

/-- The seventeen digits between the header and the final UV. -/
def message (t z : Nat) := 25^10*bits 7 z+bits 10 t

theorem card_low (s : Nat) : card s%25=6 := by unfold card; omega
theorem card_lt (s : Nat) : card s<5^22 := by
  have := bits_lt 10 s
  unfold card; omega

theorem card_inj {s t : Nat} (hs : s≤1023) (ht : t≤1023) (eq : card s=card t) : s=t := by
  unfold card at eq
  exact bits_inj (k := 10) (by omega) (by omega) (by omega)

theorem message_lt (t z : Nat) : message t z<25^17 := by
  have := bits_lt 10 t
  have := bits_lt 7 z
  unfold message; omega

theorem message_inj {s t z w : Nat} (hs : s≤1023) (ht : t≤1023) (hz : z≤12) (hw : w≤12)
    (eq : message s z=message t w) : s=t ∧ z=w := by
  have := bits_lt 10 s
  have := bits_lt 10 t
  unfold message at eq
  exact ⟨bits_inj (k := 10) (by omega) (by omega) (by omega),
    bits_inj (k := 7) (by omega) (by omega) (by omega)⟩

theorem written_label (a t z : Nat) :
    25*(25^17*a+message t z)+6 ≡ card t [MOD 5^22] := by
  rw [show 25*(25^17*a+message t z)+6=5^22*(25^7*a+bits 7 z)+card t by
    unfold message card; omega]
  exact Nat.ModEq.modulus_mul_add

/-- Words written by complete clock ticks. -/
inductive Script : Nat → Nat → Prop
  | nil : Script 0 0
  | next {i n b : Nat} (prior : Script i n) (bit : b≤1) : Script (i+1) (25*n+(6+9*b))

namespace Script

theorem write {i n : Nat} (h : Script i n) (k s : Nat) :
    Script (i+k) (25^k*n+bits k s) := by
  induction k generalizing s with
  | zero => simpa [bits] using h
  | succ k ih =>
    rw [bits,pow_succ,show 25^k*25*n+(25*bits k (s/2)+(6+9*(s%2)))=
      25*(25^k*n+bits k (s/2))+(6+9*(s%2)) by ring]
    exact .next (ih _) (by omega)

theorem dispatch (t z : Nat) : Script 17 (message t z) := by
  have head : Script 7 (bits 7 z) := by simpa using nil.write 7 z
  exact head.write 10 t

end Script

/-- The register modulus: eleven label digits, one factor of five for
the arithmetic letter, and eighteen pairs of factors of five. -/
abbrev width : Nat := 5^59

/-- Register at completion of an HV instruction from 278 to its return label. -/
def stop := 130936930101904633071778031835714990665651

theorem stop_card : 6*stop ≡ card 790 [MOD 5^22] := by decide

theorem stop_eq : 25*(25^17*(10*card 278+1)+message 790 0)+6 ≡ 6*stop [MOD width] := by decide

end Planar.Drum
