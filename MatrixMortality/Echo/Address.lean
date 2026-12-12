import MatrixMortality.Echo.Relay
import MatrixMortality.Echo.Stripe

/-!
# Addresses for a packet of identical logical letters

The low field stores a symbol, alternating bits of the ordinal, and a
free correction of either zero or seven. The two corrections have disjoint
residues modulo sixteen. The high field is the inherited phase.
-/

namespace MatrixMortality.Echo

/-- There is room for a tag digit above the two low quaternary digits. -/
structure Plate (α : Type) where
  /-- Number of quaternary positions below the branch bit. -/
  depth : ℕ
  /-- Distinct position for the name of each symbol. -/
  tag : α ↪ ℕ
  room : ∀ x, tag x + 3 ≤ depth

namespace Plate
variable {α : Type} (p : Plate α)

/-- Enough space for any given finite alphabet. -/
noncomputable def ofFinite (α : Type) [Finite α] : Plate α := by
  letI := Fintype.ofFinite α
  exact ⟨Fintype.card α + 3, (Fintype.equivFin α).toEmbedding.trans Fin.valEmbedding,
    fun x => Nat.add_le_add_right ((Fintype.equivFin α x).isLt.le) 3⟩

/-- One half of a packet, assigned to one child. -/
def half := 4^p.depth
/-- Number of physical nodes per logical letter. -/
def width := 2*p.half
/-- Number of table entries. -/
def span := 4*p.width

theorem positive : 0<p.half := by unfold half; positivity

/-- The signal name, excluding the position and its parity correction. -/
def field (s : Signal α) := 2*4^(p.tag s.1+2) + 2*p.width*s.2.toNat

/-- Physical phase of one node. -/
def addr (s : Signal α) (i g : ℕ) := p.field s + stripe (p.depth+1) i + 7*g

variable {p} {s t : Signal α} {i j g u : ℕ}

private theorem small (p : Plate α) (s : Signal α) (i : ℕ) (bit : g<2) :
    2*4^(p.tag s.1+2) + stripe (p.depth+1) i + 7*g < 2*p.width := by
  have bound := p.room s.1
  have big : 4^3 ≤ 4^p.depth := Nat.pow_le_pow_right (by decide) (by omega)
  have fit : 4^(p.tag s.1+2+1) ≤ 4^p.depth :=
    Nat.pow_le_pow_right (by decide) bound
  have size := Stripe.size (p.depth+1) i
  rw [pow_succ] at size fit
  unfold width half
  omega

theorem addr_lt (p : Plate α) (s : Signal α) (i : ℕ) (bit : g<2) :
    p.addr s i g < p.span := by
  have := small p s i bit
  unfold addr field span
  cases s.2 <;> simp only [Bool.toNat_true,Bool.toNat_false,mul_one,mul_zero] <;> omega

private theorem nibble (p : Plate α) (s : Signal α) (i : ℕ) :
    ∃ v ≤ 5, ∃ k, 2*4^(p.tag s.1+2) + stripe (p.depth+1) i = v + 16*k := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le
    (show 1 ≤ p.depth from le_trans (by omega) (p.room s.1))
  rw [hd, Nat.add_comm 1 d, stripe, stripe, pow_succ, pow_succ]
  exact ⟨i%2+4*(i/4%2), by omega, 2*4^p.tag s.1+stripe d (i/4/4), by omega⟩

theorem decode (bit : g<2) (other : u<2) (eq : p.addr s i g=p.addr t j u) :
    s=t ∧ stripe (p.depth+1) i=stripe (p.depth+1) j := by
  have lo := small p s i bit
  have hi := small p t j other
  unfold addr field at eq
  have flags : s.2=t.2 := by
    cases h : s.2 <;> cases k : t.2
    · rfl
    · rw [h,k,Bool.toNat_false,Bool.toNat_true,mul_zero,mul_one] at eq
      omega
    · rw [h,k,Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one] at eq
      omega
    · rfl
  rw [flags] at eq
  obtain ⟨v,hv,a,ha⟩ := nibble p s i
  obtain ⟨w,hw,b,hb⟩ := nibble p t j
  have sameNibble : a=b := by
    rcases lt_trichotomy a b with lt|e|gt
    · omega
    · exact e
    · omega
  have align : stripe (p.depth+1) i + 2*4^(p.tag s.1+2) =
      stripe (p.depth+1) j + 2*4^(p.tag t.1+2) := by omega
  obtain ⟨tag,same⟩ := Stripe.separate align
  exact ⟨Prod.ext (p.tag.injective (by omega)) flags,same⟩

theorem upper (p : Plate α) {i : ℕ} (hi : i<p.half) :
    stripe (p.depth+1) i < p.half ∧ p.half ≤ stripe (p.depth+1) (p.half+i) := by
  obtain ⟨a,b⟩ := Stripe.top (d := p.depth) hi
  have := Stripe.le p.depth i
  unfold half at hi ⊢
  omega

theorem odd_field (p : Plate α) (s : Signal α) : p.field s % 2 = 0 := by
  simp [field,Nat.mul_assoc]

end Plate
end MatrixMortality.Echo
