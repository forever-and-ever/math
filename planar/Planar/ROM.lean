import Planar.Undecidable

/-! A fixed integer stores a cyclic mask. Read that mask in parallel with a
periodic unary counter by adding their p-adic digit streams. -/

namespace Planar.ROM
open Mortality Mortality.Compiler FixedAllocation Tape Network
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Periodic predicate; its last position is reserved as a delimiter. -/
structure Mask where
  /-- Number of positions including the delimiter. -/
  span : Nat
  two_le : 2 ≤ span
  /-- Acceptance bit at each position. -/
  allowed : Nat → Bool
  /-- Phase offset encoded in the delimiter digit. -/
  color : Nat

/-- The three symbols of the cyclic table. -/
inductive Cat | yes | no | last deriving DecidableEq, Repr

/-- Signed base-prime digit encoding a table symbol. -/
def Cat.d : Cat → Int | .yes => -1 | .no => 1 | .last => 3

/-- Virtual phase offset advertised by a delimiter. -/
def Mask.offset (m : Mask) : Cat → Nat | .last => m.color | _ => 0
/-- Table digit including its delimiter’s virtual phase. -/
def Mask.code (m : Mask) (c : Cat) : Int := c.d+6*(m.offset c:Int)

/-- Read a table entry, giving precedence to the delimiter. -/
def Mask.cat (m : Mask) (i : Nat) : Cat :=
  if i+1=m.span then .last else if m.allowed i then .yes else .no

/-- Little-endian integer formed from a finite string of digits. -/
def suffix (f : Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => f i + P*suffix f (i+1) k

/-- Integer encoding the table suffix starting at the given index. -/
def Mask.rom (m : Mask) (i : Nat) := suffix (fun j => m.code (m.cat j)) i (m.span-i)

/-- Successor with wraparound at the delimiter. -/
def Mask.next (m : Mask) (i : Nat) := (i+1)%m.span

/-- Deletion digit including the wraparound correction. -/
def Mask.read (m : Mask) (c : Cat) (b : Int) :=
  m.code c + b - (if c = .last then P*m.rom 0 else 0)

theorem advance (m : Mask) {i : Nat} (hi : i<m.span) (b : Int) :
    m.rom i + b - m.read (m.cat i) b = P*m.rom (m.next i) := by
  by_cases last : i+1=m.span
  · have hcat : m.cat i=.last := by simp [Mask.cat,last]
    simp [Mask.rom, Mask.read, hcat, Mask.next, last, show m.span-i=1 by omega, suffix]
  · have ne : m.cat i ≠ .last := by simp [Mask.cat,last]; split <;> decide
    have hnext : m.next i=i+1 := Nat.mod_eq_of_lt (by omega)
    simp only [Mask.read, if_neg ne, sub_zero, hnext]
    change suffix _ i (m.span-i) + b - _ = _
    rw [show m.span-i=(m.span-(i+1))+1 by omega, suffix]
    unfold Mask.rom
    ring

/-- Unary point translated by a table suffix in its phase chart. -/
def smear (q : Nat) (h : Int) (z n : Nat) :=
  phasePoint q (P^z+h*(1-P^(n+1))) (1-P^(n+1))

private theorem act (s t : Nat) (d a b : Int) :
    (letter s t d 0 0).act codingPrime (phasePoint s a b) = phasePoint t (a-d*b) (P*b) := by
  simp only [letter,PhysicalTemplate.act,PhysicalTemplate.matrix,physicalLetter,phasePoint,
    chart,chartInverse,mutation,deletion,Sign.value,IntMatrix2.mul,IntMatrix2.cast,Matrix2.apply,
    integerVector,P]
  push_cast
  congr 1 <;> ring

private theorem scaled (q : Nat) (a b : Int) :
    SameLine (phasePoint q (P*a) (P*b)) (phasePoint q a b) := by
  refine ⟨(P:Rat),by decide,?_⟩
  simp only [phasePoint_eq_integerVector,integerVector,Vec2.scale]
  push_cast
  congr 1; ring

theorem read_zero {s t z n : Nat} {a b d : Int} (h : a-d=P*b) :
    SameLine ((letter s t d 0 0).act codingPrime (smear s a (z+1) n)) (smear t b z n) := by
  simp only [smear,act,pow_succ P z]
  convert scaled t (P^z+b*(1-P^(n+1))) (1-P^(n+1)) using 2
  rw [show a=P*b+d by omega];ring

theorem read_marker {s t n : Nat} {a b d : Int} (h : a+1-d=P*b) :
    SameLine ((letter s t d 0 0).act codingPrime (smear s a 0 n)) (smear t b n n) := by
  simp only [smear,act,pow_zero]
  convert scaled t (P^n+b*(1-P^(n+1))) (1-P^(n+1)) using 2
  rw [show a=P*b+d-1 by omega,pow_succ];ring

@[simp] theorem clear (q z n : Nat) : smear q 0 z n=point q z n := by simp [smear,point]

theorem shift_chart (q o z n : Nat) (h : Int) :
    smear q h z n = smear (q+o) (h-6*(o:Int)) z n := by
  simp only [smear,phasePoint_eq_integerVector,phaseShift,Nat.cast_add]
  congr 1; ring

private theorem offset_mod (m : Mask) {i : Nat} (hi : i<m.span) : P ∣ m.rom i-m.code (m.cat i) := by
  unfold Mask.rom
  rw [show m.span-i=(m.span-(i+1))+1 by omega,suffix]
  simp

theorem tag (m : Mask) (q i z n : Nat) (hi : i<m.span) :
    InPhaseAt codingPrime (q+m.offset (m.cat i)) ((m.cat i).d+digit z) (smear q (m.rom i) z n) := by
  rw [shift_chart q (m.offset (m.cat i))]
  refine ⟨by cases m.cat i <;> cases z <;> simp [Cat.d,digit,ReservedDigit], _, _,
    one_sub_power_not_dvd _ _ codingPrime_isPrime.1 (by omega), ?_, SameLine.refl _⟩
  obtain ⟨u,hu⟩ := offset_mod m hi
  have ha : m.rom i-6*(m.offset (m.cat i):Int) = (m.cat i).d + P*u := by unfold Mask.code at hu;omega
  rw [ha]
  cases z with
  | zero => refine ⟨P^n + u*(1-P^(n+1)),?_⟩; simp [digit,pow_succ];ring
  | succ z => refine ⟨P^z + u*(1-P^(n+1)),?_⟩; simp [digit,pow_succ];ring

private def translate (k : Int) : Matrix2 := ⟨1,k,0,1⟩

private theorem translate_local (k : Int) {v : Vec2} (h : LocalAt codingPrime v) :
    LocalAt codingPrime ((translate k).apply v) := by
  obtain ⟨nz,a,b,hb,hs⟩ := h
  have eq : (translate k).apply (integerVector a b) = integerVector (a+k*b) b := by
    simp [translate,Matrix2.apply,integerVector]
  have same := hs.apply (translate k)
  rw [eq] at same
  have target := local_integerVector (numerator := a+k*b) hb
  exact LocalAt.of_sameLine target (by
    obtain ⟨c,hc,hv⟩ := same; rw [hv]; exact Vec2.scale_nonzero hc target.1) same

theorem normalized_guard {s t : Nat} {raw low k : Int} {v : Vec2}
    (congruent : raw=low+P*k) (reserved : ReservedDigit low) (hin : LocalAt codingPrime v)
    (hout : LocalAt codingPrime ((letter s t raw 0 0).act codingPrime v)) :
    InPhaseAt codingPrime s low v := by
  apply physicalLetter_input_inPhaseAt (targetPhase := t) (preCoefficient := 0)
    (postSign := .positive) (postCoefficient := 0) codingPrime_isPrime reserved hin
  have eq : (letter s t low 0 0).act codingPrime v =
      (translate k).apply ((letter s t raw 0 0).act codingPrime v) := by
    rw [congruent]
    simp only [letter,PhysicalTemplate.act,PhysicalTemplate.matrix,physicalLetter,chart,chartInverse,
      mutation,deletion,Sign.value,IntMatrix2.mul,IntMatrix2.cast,Matrix2.apply,translate,P]
    push_cast
    congr 1 <;> ring
  change LocalAt codingPrime ((letter s t low 0 0).act codingPrime v)
  rw [eq]; exact translate_local k hout

theorem colored_guard {s t o : Nat} {raw low k : Int} {v : Vec2}
    (congruent : raw=low+6*(o:Int)+P*k) (reserved : ReservedDigit low) (hin : LocalAt codingPrime v)
    (hout : LocalAt codingPrime ((letter s t raw 0 0).act codingPrime v)) :
    InPhaseAt codingPrime (s+o) low v := by
  have eq : (letter s t raw 0 0).matrix codingPrime =
      (letter (s+o) t (raw-6*(o:Int)) 0 0).matrix codingPrime := by
    simp only [letter,PhysicalTemplate.matrix,physicalLetter,chart,chartInverse,phaseShift,mutation,deletion,
      Sign.value,IntMatrix2.mul,Nat.cast_add]
    congr 1 <;> ring
  apply normalized_guard (k := k) (t := t) (raw := raw-6*(o:Int)) (by omega) reserved hin
  change LocalAt codingPrime (((letter (s+o) t (raw-6*(o:Int)) 0 0).matrix codingPrime).cast.apply v)
  rw [←eq];exact hout

end Planar.ROM
