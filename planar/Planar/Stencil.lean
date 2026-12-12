import Planar.Lookup
import Planar.Live

/-!
# Compiling a periodic set of legal counter values

Only multiples of seven are used. The two reserved positions before the
end of the period therefore give a unique synchronization pattern without
allowing any spurious move. They are not additional program states.
-/

namespace Planar.Sieve
open Mortality OneCounter Compiler Tape Flow

/-- Numerical data for a finite periodic program. -/
structure Stencil where
  /-- Number of positions in a full turn. -/
  span : Nat
  positive : 0 < span
  aligned : 7 ∣ span
  /-- The permitted exponents. -/
  legal : Nat → Prop
  outside : ∀ n, span ∣ n → ¬legal n
  spaced : ∀ n, legal n → 7 ∣ n
  cycle : ∀ n, 0 < n → (legal (n+span) ↔ legal n)
  /-- Distances to subtract, less the first mandatory deletion. -/
  skip : Edit → Nat
  /-- Amount to subtract after a proportional operation. -/
  fee : Ratio → Nat
  /-- Amount to add for a test or an increment. -/
  rise : Bool → Nat

namespace Stencil
variable (s : Stencil)

/-- The bit at i is inspected by an exponent of i+1. -/
def lit (i : Nat) : Prop := s.legal (i+1) ∨ s.span ∣ i+2 ∨ s.span ∣ i+3

open Classical in
/-- The two marker bits also provide a delimiter, not a third table symbol. -/
noncomputable def ink (i : Nat) : Int := if s.lit i then 2 else 0

theorem ink_on (i : Nat) : s.ink i = 2 ↔ s.lit i := by simp [ink]
theorem ink_off (i : Nat) : s.ink i = 0 ↔ ¬s.lit i := by simp [ink]

private theorem near {i : Nat} (h : s.lit i) : 7 ∣ i+1 ∨ 7 ∣ i+2 ∨ 7 ∣ i+3 :=
  h.imp (s.spaced _) (Or.imp (dvd_trans s.aligned) (dvd_trans s.aligned))

private theorem periodic (i : Nat) : s.ink (i+s.span) = s.ink i := by
  have eq : s.lit (i+s.span) ↔ s.lit i := by
    unfold lit
    rw [show i+s.span+1=i+1+s.span by omega, s.cycle _ (by omega),
      show i+s.span+2=i+2+s.span by omega, show i+s.span+3=i+3+s.span by omega,
      Nat.dvd_add_self_right, Nat.dvd_add_self_right]
  unfold ink
  split <;> split <;> first | rfl | tauto

/-- The binary table satisfying the synchronization contract. -/
noncomputable def ribbon : Ribbon where
  size := s.span
  large := by have := s.aligned; have := s.positive; omega
  bit := s.ink
  binary i := by unfold ink; split <;> simp
  cycle := s.periodic
  locate i first second := by
    have h := (s.ink_on i).mp first
    have k := s.near ((s.ink_on _).mp second)
    rcases h with a | a | a
    · have := s.spaced _ a
      omega
    · have := dvd_trans s.aligned a
      have other := (s.ink_on _).mp second
      rcases other with b | b | b
      · exact False.elim (s.outside _ a b)
      · exact b
      · have := dvd_trans s.aligned b
        omega
    · exact a
  endPair i endAt := by
    refine ⟨(s.ink_on _).mpr (.inr (.inr endAt)), (s.ink_on _).mpr (.inr (.inl endAt)),
      (s.ink_off _).mpr ?_⟩
    have tag := dvd_trans s.aligned endAt
    rintro (legal | extra | extra)
    · exact s.outside _ endAt legal
    · have := dvd_trans s.aligned extra
      omega
    · have := dvd_trans s.aligned extra
      omega

/-- The table and operations installed in the same fixed circuit. -/
noncomputable def board : Board :=
  ⟨s.ribbon.load, s.ribbon.unload, s.skip, s.fee, s.rise⟩

/-- A physical move accepted by the address table. -/
def Step (n m : Nat) : Prop := Move s.board n m ∧ s.legal m

theorem clean {n : Nat} (pos : 0 < n) (grid : 7 ∣ n) :
    s.ribbon.bit (n-1) = 2 ↔ s.legal n := by
  change s.ink (n-1) = 2 ↔ _
  rw [ink_on, lit, Nat.sub_add_cancel pos]
  have small : ¬s.span ∣ n-1+2 := fun h => by have := dvd_trans s.aligned h; omega
  have large : ¬s.span ∣ n-1+3 := fun h => by have := dvd_trans s.aligned h; omega
  simp only [small, large, or_false]

theorem table_read {n : Nat} {t : Test} (installed : t.board = s.board)
    (pos : 0 < n) (grid : 7 ∣ n) :
    t.pending n ⤳ check (s.legal n) (t.run (idle n)) := by
  rw [← s.clean pos grid]
  exact s.ribbon.lookup t (by rw [installed]; rfl) (by rw [installed]; rfl) pos (by omega)

end Stencil
end Planar.Sieve
