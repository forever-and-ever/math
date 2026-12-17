import Planar.RelayTap

/-!
# Bits and one-hot sums

The projection onto a set of drivers is a single bit once at most
one edge has fired. In the converse this conclusion is obtained
from the integer sum at an actual capacity check.
-/

namespace Planar.Relay
open Prism (Bit)

noncomputable section
open Classical

/-- An indicator written into an integer field. -/
def lamp (p : Prop) : ℤ := if p then 1 else 0

namespace lamp

theorem lit {p : Prop} (h : p) : lamp p = 1 := if_pos h

theorem dark {p : Prop} (h : ¬p) : lamp p = 0 := if_neg h

theorem flip (p : Prop) : lamp (¬p) = 1-lamp p := by
  by_cases h : p <;> simp [lamp,h]

theorem bit (p : Prop) : Bit (lamp p) := by by_cases h : p <;> simp [Bit,lamp,h]

theorem one {p : Prop} : lamp p = 1 ↔ p := by simp [lamp]

theorem zero {p : Prop} : lamp p = 0 ↔ ¬p := by simp [lamp]

theorem iff {p q : Prop} : lamp p = lamp q ↔ (p ↔ q) :=
  ⟨fun h => by rw [← one (p := p),h,one],fun h => by rw [h]⟩

theorem recover {i : ℤ} (b : Bit i) : lamp (i = 1) = i := by
  rcases b with rfl|rfl <;> simp [lamp]

theorem exclusive {p q : Prop} : Bit (lamp p+lamp q) ↔ (p → q → False) := by
  by_cases x : p <;> by_cases y : q <;> simp [Bit,lamp,x,y]

theorem select (p q : Prop) : lamp (p ∧ q) = lamp p * lamp q := by
  by_cases x : p <;> simp [lamp,x]

variable {ι : Type} [Fintype ι] {S T : Set ι}

theorem total : Bit (∑ i, lamp (i ∈ S)) ↔ S.Subsingleton := by
  let f := Finset.univ.filter fun i => i ∈ S
  have count : ∑ i, lamp (i ∈ S) = (f.card:ℤ) := by
    rw [show f.card = _ from Finset.card_filter _ _]
    simp [lamp]
  rw [count]
  have small : Bit (f.card:ℤ) ↔ f.card ≤ 1 := by unfold Bit; omega
  rw [small,Finset.card_le_one]
  simp [f,Set.Subsingleton]

theorem subset (small : S.Subsingleton) (T : Set ι) :
    (∑ i, lamp (i ∈ S)*lamp (i ∈ T)) = lamp (∃ i ∈ S, i ∈ T) := by
  by_cases openAt : S.Nonempty
  · obtain ⟨a,hit⟩ := openAt
    have pick : (∃ i ∈ S, i ∈ T) ↔ a ∈ T :=
      ⟨fun ⟨_,h,ok⟩ => small h hit ▸ ok,fun ok => ⟨a,hit,ok⟩⟩
    rw [Finset.sum_eq_single a,lit hit,one_mul,pick]
    · exact fun i _ ne => by rw [dark (fun hi => ne (small hi hit)),zero_mul]
    · simp
  · have closed : ∀ i, i ∉ S := fun i h => openAt ⟨i,h⟩
    simp [lamp,closed]

end lamp

end

end Planar.Relay
