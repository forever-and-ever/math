import MatrixMortality.RelayReader
import Planar.RelayEnd

/-!
# One arithmetic tick is two physical frames

The arithmetic uses integer Laurent sums. Its ring for checking
leading terms can be exactly the place used by the physical reader.
The auxiliary ring is needed only to type the polynomial coefficients.
-/

namespace Planar.Relay
open Sieve Calendar MatrixMortality.ReturnHinge

/-- Synchronization of the two proofs, including their residue tests. -/
structure Tick {q : ℚ} (s : Place q) (c : Clock) (L : ℕ) : Prop where
  /-- One frame has at least one digit. -/
  length : 0 < L
  /-- Physical radix bound. -/
  small : |q| ≤ 1/1000
  /-- Real estimates and congruences use the very same number. -/
  period : c.Z = (q^7)^(2*L)
  /-- The leading test is at the reader's place. -/
  localAt : c.ring = s.ring
  /-- Sufficient for all bounded-mass comparisons. -/
  clear : Clear s 50000

variable {q x y : ℚ} {s : Place q} {c : Clock} {L k : ℕ} {n d : ℤ}

theorem radix_mem (R M : ℕ) : radix (51859*R) M ∈ localRing := by
  change ∃ m n : ℤ, ¬(51859:ℤ) ∣ n ∧ n*radix (51859*R) M = (m:ℚ)
  refine ⟨-(M:ℤ),51859*R*M+1,?_,?_⟩
  · have yes : (51859:ℤ) ∣ 51859*R*M := dvd_mul_of_dvd_left (dvd_mul_right ..) _
    exact fun bad => (by decide : ¬ (51859:ℤ) ∣ 1) ((dvd_add_right yes).mp bad)
  · rw [radix]
    push_cast
    field_simp

theorem tick_tail (h : 0 < k) (mem : x ∈ s.ring) :
    Reads s 1 ((q^7)^k*x) 0 := by
  have order : 1 ≤ 7*k := by omega
  rw [← pow_mul]
  exact (Reads.tail (s := s) _ |>.lower order |>.mul (Reads.exact_of mem)).alter (zero_mul _)

theorem mount (h : 0 < L) (neg : q < 0) (size : |q| ≤ 1/1000)
    (mem : q ∈ localRing) (clear : Clear s 50000) : ∃ c, Tick s c L := by
  let z : R := ⟨(q^7)^(2*L),localRing.pow_mem (localRing.pow_mem mem 7) _⟩
  have pos : 0 < (z:ℚ) := by
    change 0 < (q^7)^(2*L)
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero (pow_ne_zero _ neg.ne)) _
  have test {d : ℤ} (small : |d| ≤ 1000) (a : ℚ) (ha : a ∈ s.ring)
      (eq : (d:ℚ) = z*a) : d = 0 := by
    have cap := abs_le.mp small
    exact clear.erase (by omega) (eq.symm ▸ tick_tail (by omega : 0 < 2*L) ha)
  exact ⟨⟨z,s.ring,s.ring.pow_mem (s.ring.pow_mem s.small 7) _,test,pos⟩,h,size,rfl,rfl,clear⟩

theorem Price.strip (p : Price c x n) :
    ∃ (e : ℤ) (y : ℚ), x = e+c.Z*y ∧ |e| ≤ n ∧ Price c y n := by
  obtain ⟨a,rfl,cost⟩ := p
  obtain ⟨e,b,eq,cap,t⟩ := cost.strip
  exact ⟨e,b,by rw [eq]; push_cast; rfl,cap,b,rfl,t⟩

namespace Tick

variable (t : Tick s c L)
include t

theorem scale : |q| ≤ 1 := t.small.trans (by norm_num)

theorem pay (p : Price c x n) : Meter s n x := by
  refine ⟨t.localAt ▸ p.in_ring,?_⟩
  have unit : |c.Z| ≤ 1 := by
    rw [t.period]
    exact ((Meter.scale (s := s) t.scale 7).power _).size
  obtain ⟨a,rfl,cost⟩ := p
  induction cost with
  | literal d => rw [Subring.coe_intCast,Int.cast_abs]
  | delay h ih =>
    rw [Subring.coe_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_right unit (abs_nonneg _)).trans (by rw [one_mul]; exact ih)
  | add _ _ left right =>
    rw [Subring.coe_add,Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add left right)
  | relax _ le ih => exact ih.trans (Int.cast_le.mpr le)

theorem low (m : Minor c x d) : Reads s 1 x d := by
  obtain ⟨y,rfl⟩ := m
  have loc : (y:ℚ) ∈ s.ring := t.localAt ▸ y.property
  change Reads s 1 (d+c.Z*↑y) d
  rw [t.period]
  have pos := t.length
  exact ((Reads.exact_of (s.cast d)).add (tick_tail (by omega) loc)).alter (add_zero _)

theorem quotient (p : Price c x n) (m : Minor c x d) (lim : n ≤ 10000)
    (small : |d| ≤ 100) : ∃ y, Meter s n y ∧ x = d+c.Z*y := by
  obtain ⟨e,y,line,cap,r⟩ := p.strip
  have diff : Reads s 1 ((↑(e-d)):ℚ) 0 := by
    have leading : Minor c x e := ⟨⟨y,r.in_ring⟩,line⟩
    rw [Int.cast_sub]
    exact ((t.low leading).symm.sub (t.low m).symm).alter (sub_self _)
  have a := abs_le.mp cap
  have b := abs_le.mp small
  have eq := sub_eq_zero.mp (t.clear.erase (by omega) diff)
  exact ⟨y,t.pay r,eq ▸ line⟩

theorem rapid : |c.Z| ≤ 1/1000000 := by
  have pos := t.length
  have tail := Meter.scale (s := s) t.scale (7*(2*L)-2)
  have cap := Cap.mul (Cap.pow t.small 2) tail.size
  rw [t.period,← pow_mul,← Nat.add_sub_of_le (show 2 ≤ 7*(2*L) by omega),pow_add]
  exact cap.relax (by norm_num)

end Tick
end Planar.Relay
