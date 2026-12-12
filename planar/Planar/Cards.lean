import Planar.Drum

/-!
# The nineteen-digit instruction

The first position records the arithmetic. The following eighteen bits
are a one, a three-bit test and the fourteen-bit destination. Digits
are stored in base five. A label ends in 001, so its small multiples
can be identified even while the next instruction is being assembled.
-/

namespace Planar.Drum
open Mortality

/-- Read k binary digits in base five, units digit last. -/
def bits : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => 5*bits k (n/2)+n%2

theorem bits_lt (k n : Nat) : bits k n < 5^k := by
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

/-- Labels occupy fourteen positions. -/
def card (s : Nat) := 5^13+125*bits 9 s+1

/-- All but the last bit of a dispatch. -/
def message (t z : Nat) := 5^16+5^13*bits 3 z+card t/5

theorem card_low (s : Nat) : card s%125=1 := by unfold card; omega
theorem card_lt (s : Nat) : card s<5^14 := by
  have := bits_lt 9 s
  unfold card; omega

theorem card_inj {s t : Nat} (hs : s≤278) (ht : t≤278) (eq : card s=card t) : s=t := by
  unfold card at eq
  exact bits_inj (k := 9) (by omega) (by omega) (by omega)

theorem message_lt (t z : Nat) : message t z<5^17 := by
  have := bits_lt 3 z
  have := card_lt t
  unfold message; omega

theorem message_inj {s t z w : Nat} (hs : s≤278) (ht : t≤278) (hz : z≤6) (hw : w≤6)
    (eq : message s z=message t w) : s=t ∧ z=w := by
  have := card_lt s
  have := card_lt t
  have := card_low s
  have := card_low t
  unfold message at eq
  exact ⟨card_inj hs ht (by omega), bits_inj (k := 3) (by omega) (by omega) (by omega)⟩

/-- Closing the instruction exposes the new label. -/
theorem written_label (a t z : Nat) :
    5*(5^17*a+message t z)+1 ≡ card t [MOD 5^14] := by
  have := card_low t
  unfold message
  rw [show 5*(5^17*a+(5^16+5^13*bits 3 z+card t/5))+1=
    5^14*(5^4*a+5^3+bits 3 z)+card t by omega]
  exact Nat.ModEq.modulus_mul_add

/-- Certified bit strings, beginning with a one. -/
inductive Script : Nat → Nat → Prop
  | first : Script 1 1
  | next {i n b : Nat} (prior : Script i n) (bit : b≤1) : Script (i+1) (5*n+b)

namespace Script

theorem length {i n : Nat} (h : Script i n) : 1 ≤ i ∧ n<5^i := by
  induction h with
  | first => decide
  | next _ b ih => rw [pow_succ]; omega

theorem write {i n : Nat} (h : Script i n) (k s : Nat) :
    Script (i+k) (5^k*n+bits k s) := by
  induction k generalizing s with
  | zero => simpa [bits] using h
  | succ k ih =>
    rw [bits,pow_succ,show 5^k*5*n+(5*bits k (s/2)+s%2)=
      5*(5^k*n+bits k (s/2))+s%2 by ring]
    exact .next (ih _) (by omega)

theorem dispatch (t z : Nat) : Script 17 (message t z) := by
  have head := (first.write 3 z).next (b := 1) le_rfl
  have label := (head.next (b := 0) (by decide)).write 9 t
  have tail := (label.next (b := 0) (by decide)).next (b := 0) (by decide)
  rw [show message t z=5*(5*(5^9*(5*(5*(5^3*1+bits 3 z)+1)+0)+bits 9 t)+0)+0 by
    unfold message card; omega]
  exact tail

end Script

/-- One clock-only instruction after reaching 278 fixes the entire register. -/
def stop := 5^19*card 278+5*message 278 0+1

theorem stop_card : stop ≡ card 278 [MOD 5^14] := by decide
theorem stop_low : stop%125=1 := by decide

end Planar.Drum
