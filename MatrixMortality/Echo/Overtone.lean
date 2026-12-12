import MatrixMortality.Echo.Schedule

/-!
# The two advanced transitions

Replacing a pulse by a triple advances its first two transitions by
one tick when both the input mark and the table bit are present.
-/

namespace MatrixMortality.Echo.Beacon

variable (p : Beacon) (r : ℚ) (j : ℕ)

/-- Offset of the constant background. -/
def bias := (p.b:ℚ)*r^(p.h+1)/(1-r^p.b)

/-- Weight of one mark in the input queue. -/
def weight := (p.b:ℚ)*(r^p.h+r^(p.h+1))

/-- Weight of a whole finite queue, starting at cell zero. -/
def marks (w : List Bool) := p.weight r * RationalBlock.value (r^p.b) (w.map Bool.toNat)

theorem marks_append (u v : List Bool) :
    p.marks r (u++v) = p.marks r u + r^(p.b*u.length)*p.marks r v := by
  rw [marks, List.map_append,RationalBlock.value_append,List.length_map,pow_mul,marks,marks]
  ring

@[simp]
theorem marks_blank (n : ℕ) : p.marks r (List.replicate n false)=0 := by
  induction n with
  | zero => simp [marks,RationalBlock.value]
  | succ n ih =>
    rw [List.replicate_succ,← List.singleton_append,marks_append,ih]
    simp [marks,RationalBlock.value]

theorem marks_output (x : Bool) :
    p.marks r (p.output j x) = (p.early j:ℚ)*x.toNat*p.weight r*
      (r^p.b)^(p.period+p.place j)*(1+r^p.b) := by
  cases x with
  | false => simp [output]
  | true =>
    cases eq : p.fire (j%p.period) with
    | none => simp [output,eq,early]
    | some i =>
      have two (n : ℕ) :
          p.marks r (true::true::List.replicate n false)=p.weight r*(1+r^p.b) := by
        change p.marks r ([true,true] ++ List.replicate n false)=_
        rw [marks_append,marks_blank]
        simp [marks,RationalBlock.value]
      simp only [output,eq,if_true,early,place,marks_append,marks_blank,List.length_replicate,
        two,Option.isSome_some,Option.getD_some,Bool.toNat_true,Nat.cast_one,pow_mul,pow_add]
      ring

theorem value_clock (x : Bool) :
    RationalBlock.value r (p.clock j x) =
      RationalBlock.value r (p.clock j false) + p.marks r [x] := by
  have size := p.left_length j
  have right : p.h=(p.left j).length+1 := size.symm
  simp only [clock,RationalBlock.value_append,List.length_append,focus,List.length_cons,
    List.length_nil,RationalBlock.value,marks,weight,List.map_cons,List.map_nil,Bool.toNat_false,
    Nat.cast_add,Nat.cast_mul,Nat.cast_zero,right,pow_succ]
  ring

theorem focus_score (x : Bool) (unit : 1-r^p.b≠0) :
    pulse r (p.focus j x) + gain r (p.focus j x)*rest r p.b = rest r p.b +
      (p.early j:ℚ)*x.toNat*r^(p.b-1)*(1+r)*(1+r^p.b) := by
  have odd := p.b_odd
  have hi := p.wide
  have even : (p.b-1)%2=0 := by omega
  have prod : r^(p.b-1)*r=r^p.b := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  have pow := neg_pow_of_odd r odd
  have low := neg_pow_of_even r even
  have fix : r^p.b*rest r p.b=r^p.b+rest r p.b := by
    unfold rest
    field_simp
    ring
  have code := p.early_bit j
  rcases (by omega : p.early j=0 ∨ p.early j=1) with e|e <;> cases x <;>
    simp only [focus,e,Bool.toNat_true,Bool.toNat_false,mul_zero,mul_one,Nat.sub_zero,
      zero_add,add_zero,Nat.cast_zero,Nat.cast_one,pulse,gain_cons,pow_succ,pow_zero,pow,
      low,show gain r []=1 by simp [gain]] <;>
    grobner

end MatrixMortality.Echo.Beacon
