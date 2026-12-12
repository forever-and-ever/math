import Planar.Seal

/-!
# Assigning a prime to each column and each cell

The same prime pins a position in the program and an earlier position
on the calibration path. The two conditions determine the width modulo
that prime. Column primes instead divide the width.
-/

namespace Planar.Street
open Locks
noncomputable section

/-- Columns occupy a disjoint range of prime indices. -/
def column (c : Nat) := pin (ramp+1+c)

theorem pin_bound (i : Nat) : limit < pin i :=
  lt_of_le_of_lt (Nat.le_add_left _ _) (large i)

/-- All the parameters used by the address program. -/
structure Gauge where
  /-- Offset of the origin. -/
  bias : Nat
  /-- Vertical translation. -/
  width : Nat
  /-- Number of slots per logical increment. -/
  slots : Nat
  /-- Unit left after removing 360 from the logical stride. -/
  weight : Nat
  room : ramp+goal+100 < bias
  size : bias < width
  tall : limit < slots
  unit : Nat.Coprime weight 30
  stride_eq : width*slots=360*weight
  base : bias ≡ 1 [MOD 30*anchor]
  step : 30*anchor ∣ width+1
  horizontal : ∀ c ≤ ramp+goal, column c ∣ width ∧ bias ≡ c [MOD column c]
  vertical : ∀ i, 0 < i → i≤ramp →
    pin i ∣ slots ∧ Nat.Coprime (pin i) width ∧ bias ≡ i [MOD pin i]
  align : ∀ l c, 0 < l → l≤last → c≤goal →
    bias+width*l ≡ ramp+c [MOD pin (index l c)]
  floor : anchor ∣ slots
  complete : ∀ w, anchor ∣ w → (∀ i, 0 < i → i≤ramp → pin i ∣ w) → slots ∣ w

namespace Gauge
variable {i c l : Nat}

private theorem inverse (big : 0 < l) (bound : l≤last) (small : c≤goal)
    (id : index l c=i) :
    ∃ d, ¬pin i ∣ d ∧ i+d*l ≡ ramp+c [MOD pin i] := by
  have size := pin_bound i
  have hi := (index_bound bound small).2
  rw [id] at hi
  have larger : ramp+c < pin i ∧ l < pin i := by
    unfold goal at small
    unfold last at bound
    unfold limit ramp at size
    unfold ramp; omega
  have co : Nat.Coprime l (pin i) :=
    ((prime i).coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd big h).not_gt larger.2).symm
  obtain ⟨m,_,inv⟩ := Nat.exists_mul_mod_eq_one_of_coprime co (prime i).one_lt
  have one : l*m ≡ 1 [MOD pin i] := inv.trans (Nat.mod_eq_of_lt (prime i).one_lt).symm
  let d := m*(ramp+c-i)
  have eq : i+d*l ≡ ramp+c [MOD pin i] := by
    have mul := one.mul_right (ramp+c-i)
    rw [one_mul] at mul
    rw [show d*l=l*m*(ramp+c-i) by unfold d; ring]
    simpa only [Nat.add_sub_of_le (by omega : i≤ramp+c)] using mul.add_left i
  refine ⟨d,fun bad => ?_,eq⟩
  have zero := (dvd_mul_of_dvd_left bad l).modEq_zero_nat.add_left i
  rw [add_zero] at zero
  have wrong := (zero.symm.trans eq).eq_of_lt_of_lt (by omega) larger.1
  omega

/-- One residue of the width per calibration index. -/
private theorem widths (i : Nat) : ∃ d, ¬pin i ∣ d ∧
    ∀ l c, 0 < l → l≤last → c≤goal → index l c=i → i+d*l ≡ ramp+c [MOD pin i] := by
  by_cases used : ∃ l c, 0 < l ∧ l≤last ∧ c≤goal ∧ index l c=i
  · obtain ⟨l,c,lo,hi,sz,id⟩ := used
    obtain ⟨d,nz,eq⟩ := inverse lo hi sz id
    refine ⟨d,nz,?_⟩
    intro j u _ _ bound same
    have unique : j=l ∧ u=c := by
      unfold index pitchSlot at id same
      unfold goal at sz bound
      omega
    rwa [unique.1,unique.2]
  · exact ⟨1,fun h => ((prime i).one_lt.not_ge (Nat.le_of_dvd (by decide) h)),
      fun l c lo hi sz id => False.elim (used ⟨l,c,lo,hi,sz,id⟩)⟩

private theorem extent : ∃ a : Nat, Nat.Coprime a 30 ∧ limit < anchor*a ∧
    (∀ i, 0 < i → i≤ramp → pin i ∣ anchor*a) ∧
    ∀ w, anchor ∣ w → (∀ i, 0 < i → i≤ramp → pin i ∣ w) → anchor*a ∣ w := by
  let s := Finset.Icc 1 ramp
  let a := ∏ i ∈ s, pin i
  have co : Nat.Coprime a (30*anchor) := Nat.coprime_prod_left_iff.mpr fun i _ => fresh i
  obtain ⟨left,right⟩ := Nat.coprime_mul_iff_right.mp co
  have cover (i : Nat) (lo : 0 < i) (hi : i≤ramp) : pin i ∣ a :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨lo,hi⟩)
  refine ⟨a,left,?_,fun i lo hi => dvd_mul_of_dvd_right (cover i lo hi) _,?_⟩
  · have positive : 0 < a := Finset.prod_pos fun i _ => (prime i).pos
    exact (pin_bound 1).trans_le ((Nat.le_of_dvd positive (cover 1 (by decide) (by decide))).trans
      (Nat.le_mul_of_pos_left _ anchor_pos))
  · intro w h first
    exact right.symm.mul_dvd_of_dvd_of_dvd h (collect fun i mem =>
      first i (Finset.mem_Icc.mp mem).1 (Finset.mem_Icc.mp mem).2)

theorem exists_gauge : Nonempty Gauge := by
  choose d nonzero eq using widths
  let s := Finset.Icc 1 (ramp+1+(ramp+goal))
  let offset (i : Nat) := if i≤ramp then i else i-(ramp+1)
  let widthAt (i : Nat) := if i≤ramp then d i else 0
  obtain ⟨b,room,base,bm⟩ := realize s offset 1 (ramp+goal+100)
  obtain ⟨w,size,step,wm⟩ := realize s widthAt (30*anchor-1) b
  obtain ⟨a,unit,tall,cover,full⟩ := extent
  have advance : 30*anchor ∣ w+1 := by
    have pos := Nat.mul_pos (by decide : 0<30) anchor_pos
    have next := step.add_right 1
    rw [Nat.sub_add_cancel pos] at next
    exact Nat.modEq_zero_iff_dvd.mp (next.trans (dvd_refl _).modEq_zero_nat)
  have widthUnit : Nat.Coprime w 30 := by
    refine Nat.coprime_of_dvd fun p primeP hp h30 => ?_
    have hp' : p ∣ w+1 := h30.trans ((dvd_mul_right _ _).trans advance)
    exact primeP.one_lt.not_ge (Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right hp).mp hp'))
  have slot (i : Nat) (lo : 0 < i) (hi : i≤ramp) :
      b ≡ i [MOD pin i] ∧ w ≡ d i [MOD pin i] := by
    have mem : i ∈ s := Finset.mem_Icc.mpr ⟨lo,by omega⟩
    exact ⟨by simpa [offset,hi] using bm i mem,by simpa [widthAt,hi] using wm i mem⟩
  refine ⟨⟨b,w,anchor*a,w*(wheel*a),room,size,tall,
    widthUnit.mul_left (wheel_unit.mul_left unit),by unfold anchor; ring,base,advance,
    ?_,?_,?_,dvd_mul_right _ _,full⟩⟩
  · intro c hc
    have mem : ramp+1+c ∈ s := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hi : ¬ramp+1+c≤ramp := by omega
    refine ⟨Nat.modEq_zero_iff_dvd.mp ?_,?_⟩
    · simpa [widthAt,hi,column] using wm _ mem
    · simpa [offset,hi,column] using bm _ mem
  · intro i lo hi
    obtain ⟨biasEq,widthEq⟩ := slot i lo hi
    have free := (prime i).coprime_iff_not_dvd.mpr (nonzero i)
    exact ⟨cover i lo hi, (by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,widthEq.gcd_eq,Nat.gcd_comm]
      exact free),biasEq⟩
  · intro l c lo hi sz
    have bound := index_bound hi sz
    obtain ⟨biasEq,widthEq⟩ := slot _ bound.1 bound.2.le
    exact (biasEq.add (widthEq.mul_right l)).trans (eq _ l c lo hi sz rfl)

end Gauge
end
end Planar.Street
