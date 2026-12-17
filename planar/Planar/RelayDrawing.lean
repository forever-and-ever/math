import Planar.RelayLedger

/-!
# Physical scale from a finite drawing

Only integer positions and two finite lists are needed before choosing
the real and residue scales. Choose the digit budget first. The prime
can then be arbitrarily large without altering the real separation.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge HeptagonalRelay

/-- The mask account leaves four clear digits after each guard. -/
theorem Room.of_program {m : Rig} {T : ℕ} (p : Program m.dial m.place T)
    (wide : 4 ≤ m.radius) (space : 2*T ≤ m.radius) : Room m := by
  obtain ⟨y,paid,eq⟩ := p.mask
  obtain ⟨_,_,_,_,_,_,ink,_⟩ := m.account
  have same : pack m.q (List.replicate 20 1 ++ [0]) m.ink =
      pack m.q (List.replicate 20 1 ++ [0]) (pack m.q (List.replicate 4 0) y) := by
    rw [← ink.mask,eq,← pack_append]
    rfl
  have inject (l : List ℤ) : Function.Injective (pack m.q l) := by
    induction l with
    | nil => exact fun _ _ h => h
    | cons _ _ ih =>
      intro x z line
      rw [pack,pack] at line
      exact ih (mul_left_cancel₀ m.r_ne (add_left_cancel line))
  have le : 2*(T:ℚ) ≤ m.radius := by exact_mod_cast space
  exact ⟨wide,y,paid.relax (by linarith),(inject _ same).trans (pack_zero ..)⟩

/-- Integer data for a plate with the obligatory leading patterns
omitted from both lists. -/
structure Drawing where
  /-- Number of digits per frame. -/
  frame : ℕ
  /-- Delay between successive activations in one train. -/
  pitch : ℕ
  /-- Separation between signal copies. -/
  echo : ℕ
  /-- First challenge phase. -/
  left : ℕ
  /-- Second challenge phase. -/
  right : ℕ
  /-- Delay from end pin to end frame. -/
  lag : ℕ
  /-- Fast taps from position 25 onwards. -/
  taps : List ℤ
  /-- Background from position two onwards. -/
  bed : List ℤ
  length : 2 ≤ frame
  phase : 2 ≤ pitch
  twin : 2 ≤ echo
  first : 2 ≤ left
  second : 2 ≤ right
  clearance : pitch+25 ≤ lag
  offGrid : ¬2*frame ∣ pitch

namespace Drawing

/-- Sum of absolute coefficients. -/
def mass (l : List ℤ) := (l.map Int.natAbs).sum

/-- A common bound for the two finite series. -/
def budget (a : Drawing) := mass a.taps + mass a.bed

/-- Evaluation including the fixed initial patterns. -/
def plate (a : Drawing) (q : ℚ) : Plate q :=
  ⟨a.frame,a.pitch,a.echo,a.left,a.right,a.lag,
    pack q apron (pack q a.taps 0),q^7+(q^7)^2*pack q a.bed 0⟩

variable {q : ℚ} {s : Place q}

theorem bound (l : List ℤ) (s : Place q) (small : |q| ≤ 1) :
    Meter s (mass l) (pack q l 0) := by
  induction l with
  | nil => simpa [mass,pack] using (Meter.zero (s := s))
  | cons d l ih =>
    have cap : Meter s d.natAbs d := ⟨s.cast _,int_cap le_rfl⟩
    rw [mass,List.map_cons,List.sum_cons,Nat.cast_add,← mass,pack]
    exact cap.add (ih.damp (Meter.scale small 7))

theorem ready (a : Drawing) (s : Place q) (small : |q| ≤ 1) :
    (a.plate q).Ready s a.budget := by
  have front := (bound a.taps s small).relax
    (Nat.cast_le.mpr (Nat.le_add_right _ (mass a.bed)))
  have back := (bound a.bed s small).relax (Nat.cast_le.mpr (Nat.le_add_left _ (mass a.taps)))
  exact ⟨a.length,a.phase,a.twin,a.first,a.second,a.clearance,⟨_,front,rfl⟩,
    ⟨_,back,add_sub_cancel_left ..⟩⟩

/-- Numerical data obtained from a drawing and an independently
specified lower bound for the frame allowance. -/
structure Built (a : Drawing) (B : ℕ) (m : Rig) : Prop where
  identity : m.plate = a.plate m.q
  budgeted : B ≤ m.radius
  clear : m.plate.Ready m.place a.budget
  small : Quiet m.q (Plate.fee a.budget)
  ready : Room m
  localAt : ∃ p N : ℕ, ∃ _ : Fact p.Prime, m.q = radix N p ∧
    m.place.ring = Place.integers p

/-- Total radius including the allowance for provisional rows. -/
def radius (a : Drawing) (B : ℕ) := B+2*Plate.fee a.budget+4

/-- Real denominator scale. -/
def scale (a : Drawing) (B : ℕ) :=
  let T := Plate.fee a.budget
  51859*separation T (2*(a.radius B+21*(T+1)))

/-- Lower bound on the independently chosen prime. -/
def primeFloor (a : Drawing) (B : ℕ) :=
  let T := Plate.fee a.budget
  let D := 2*(a.radius B+21*(T+1))
  50000+4*(reserve (a.scale B)+allowance (2*T+1) D+10)

/-- Expose all numerical data needed by a verifier. -/
theorem issue (a : Drawing) (B : ℕ) {p : ℕ} (prime : p.Prime) (large : a.primeFloor B ≤ p) :
    letI : Fact p.Prime := ⟨prime⟩
    ∃ m : Rig, Built a B m ∧ m.radius = a.radius B ∧ m.q = radix (a.scale B) p ∧
      m.place.ring = Place.integers p := by
  let T := Plate.fee a.budget
  let b := B+2*T+4
  let D := 2*(b+21*(T+1))
  let R := separation T D
  let N := 51859*R
  have big : separation T D ≤ N := Nat.le_mul_of_pos_left _ (by decide : 0 < 51859)
  change 50000+4*(reserve N+allowance (2*T+1) D+10) ≤ p at large
  letI : Fact p.Prime := ⟨prime⟩
  have residue := Place.small_radix (N := N) prime.pos (dvd_refl p)
  have tower : 2 < p := by omega
  let s := Place.atPrime tower residue
  have quiet := quiet_radix big prime.pos
  have form := a.ready s quiet.small
  obtain ⟨c,y,tick,account⟩ := assemble _ _ form (show 1 ≤ b by unfold b; omega)
    (le_refl D) big prime.pos ((Place.clear tower residue).lower large)
  let m : Rig := ⟨radix N p,a.plate _,s,c,b,y,tick,a.offGrid,account⟩
  refine ⟨m,⟨rfl,show B ≤ b by unfold b; omega,form,quiet,?_,p,N,‹Fact p.Prime›,rfl,rfl⟩,
    rfl,rfl,rfl⟩
  exact Room.of_program (form.program quiet) (show 4 ≤ b by unfold b; omega)
    (show 2*T ≤ b by unfold b; omega)

theorem build (a : Drawing) (B : ℕ) : ∃ m, Built a B m := by
  obtain ⟨_,large,prime⟩ := Nat.exists_infinite_primes (a.primeFloor B)
  obtain ⟨m,h,_⟩ := a.issue B prime large
  exact ⟨m,h⟩

end Drawing
end Planar.Relay
