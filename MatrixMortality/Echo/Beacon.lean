import MatrixMortality.Echo.Address

/-!
# The table of firing positions

A node either disappears or sends two consecutive nodes. Their first
residue is a table entry plus twice the deletion ordinal. The table
entry itself must have parity opposite to the input residue.
-/

namespace MatrixMortality.Echo

/-- A periodic program of binary firings. -/
structure Beacon where
  /-- Number of possible input residues. -/
  period : ℕ
  pos : 0 < period
  even : period%2=0
  /-- First child offset, or no firing. -/
  fire : ℕ → Option ℕ
  safe : ∀ i j, fire i=some j → j<period ∧ (i+j)%2=1

/-- Raw children at a given residue of the output clock. -/
def burst (m : ℕ) (f : ℕ → Option ℕ) (k i : ℕ) :=
  match f i with
  | none => []
  | some j => [(k+j)%m,(k+j+1)%m]

/-- Raw nodes when the initial end of the tape has residue d. -/
def Beacon.fromPhase (b : Beacon) (d : ℕ) : Rule ℕ :=
  fun k => burst b.period b.fire (2*k+d)

/-- Raw nodes for a tape occupying whole periods. -/
abbrev Beacon.emit (b : Beacon) := b.fromPhase 0

namespace Plate
variable {α : Type} (p : Plate α)

theorem span_pos : 0 < p.span := by
  have := p.positive
  unfold span width
  omega

theorem span_even : p.span%2=0 := by simp [span,Nat.mul_mod]

private def matchAt (a : ℕ) (z : Signal α × ℕ) : Prop :=
  ∃ i g, g<2 ∧ a=p.addr z.1 i g ∧ z.2=stripe (p.depth+1) i

/-- The phase and stored bits; the other ordinal bits are neither
available nor needed. -/
noncomputable def read (a : ℕ) : Option (Signal α × ℕ) := by
  classical
  exact if h : ∃ z, p.matchAt a z then some h.choose else none

theorem read_addr (s : Signal α) (i : ℕ) {g : ℕ} (bit : g<2) :
    p.read (p.addr s i g)=some (s,stripe (p.depth+1) i) := by
  have fit : ∃ z, p.matchAt (p.addr s i g) z :=
    ⟨(s,stripe (p.depth+1) i),i,g,bit,rfl,rfl⟩
  unfold read
  rw [dif_pos fit]
  obtain ⟨j,u,low,eq,same⟩ := fit.choose_spec
  obtain ⟨name,place⟩ := decode bit low eq
  exact congrArg some (Prod.ext name.symm (same.trans place.symm))

/-- Cancel the stored ordinal bits. The low correction selects the required parity. -/
def offset (a u : ℕ) (x : α) :=
  (p.span-2*u+2*4^(p.tag x+2)+7*(1-a%2))%p.span

theorem offset_safe (a u : ℕ) (x : α) :
    p.offset a u x < p.span ∧ (a+p.offset a u x)%2=1 := by
  refine ⟨Nat.mod_lt _ p.span_pos,?_⟩
  have even := p.span_even
  have div : 2 ∣ p.span := Nat.dvd_of_mod_eq_zero even
  unfold offset
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ div]
  rcases le_total p.span (2*u) with le|le <;> omega

/-- The first and second halves of a packet address the two children. -/
def choose (t : Beat α) (s : Signal α) (r : ℕ) :=
  (t s.1 s.2)[if r<p.half then 0 else 1]?

/-- Choose the low correction for a given output-clock parity. -/
noncomputable def route (t : Beat α) (d a : ℕ) :=
  (p.read a).bind fun z => (p.choose t z.1 z.2).map (p.offset (a+d) z.2)

/-- Logical output after cancelling the initial clock offset. -/
noncomputable def scatter (t : Beat α) (d : ℕ) : Rule ℕ :=
  fun k => burst p.span (p.route t d) (2*k)

/-- Install a finite rule in the table. -/
noncomputable def board (t : Beat α) : Beacon where
  period := p.span
  pos := p.span_pos
  even := p.span_even
  fire := p.route t 0
  safe := by
    intro i j h
    obtain ⟨z,_,out⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp out
    exact p.offset_safe i z.2 x

/-- One node in either half of the parent packet writes two positions
of the child's packet. -/
theorem place (k a l r : ℕ) (x : α) (small : l<p.half)
    (eq : stripe (p.depth+1) r + l = stripe p.depth l + r)
    (bound : r<p.width) {e : ℕ} (bit : e<2) :
    (2*(p.width*k+r)+p.offset a (stripe (p.depth+1) r) x+e)%p.span =
      p.addr (x,offbeat k) (2*l+e) (1-a%2) := by
  let v := stripe (p.depth+1) r
  have low : 2*v≤p.span := by
    have := Stripe.le (p.depth+1) r
    unfold v span
    omega
  have h := Stripe.double p.depth l small e bit
  have mark : k=2*(k/2)+(offbeat k).toNat := by
    unfold offbeat
    by_cases odd : k%2=1 <;> simp [odd] <;> omega
  have total :
      2*(p.width*k+r)+(p.span-2*v+2*4^(p.tag x+2)+7*(1-a%2))+e =
        p.addr (x,offbeat k) (2*l+e) (1-a%2)+p.span*(k/2+1) := by
    have clock := congrArg (p.width * ·) mark
    change v + l = stripe p.depth l + r at eq
    have cut := Nat.sub_add_cancel low
    simp only [addr, field, span] at cut ⊢
    nlinarith only [clock,cut,eq,h]
  unfold offset
  rw [add_right_comm _ (_ % _) e, Nat.add_mod_mod, add_right_comm _ e, total,
    Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (p.addr_lt _ _ (by omega))

end Plate
end MatrixMortality.Echo
