import MatrixMortality.Echo.Schedule

/-!
# Reading the program

The baseline digits are periodic. Its one distinguished value 2 occurs
only at the very first tick, even when read modulo the cell width.
-/

namespace MatrixMortality.Echo.Beacon

variable (p : Beacon)

/-- Baseline program in deletion order. -/
def program (t : ℕ) := (p.clock (t/p.b) false).getD (t%p.b) 0

theorem slice (j : ℕ) {t : ℕ} (small : t<p.b) :
    p.program (j*p.b+t)=(p.clock j false).getD t 0 := by
  have pos : 0<p.b := by have := p.wide; omega
  rw [program,add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt small,
    zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt small]

theorem cycle (t : ℕ) : p.program (t+p.period*p.b)=p.program t := by
  have pos : 0<p.b := by have := p.wide; omega
  rw [program, Nat.add_mul_div_right _ _ pos, Nat.add_mul_mod_self_right, period_clock]
  rfl

private theorem range (j : ℕ) :
    ∃ w, p.clock j false=p.front j ++ w ∧ ∀ a ∈ w, a≤p.b ∧ a≠2 := by
  refine ⟨[p.h+1-(p.front j).sum] ++ List.replicate (p.before j) p.b ++
    List.replicate (p.pause j) 0 ++ p.focus j false ++ p.right j, ?_, ?_⟩
  · simp only [clock,left,List.append_assoc]
  · have := p.h_big
    have := p.head_data j
    have := p.early_bit j
    have := p.wide
    have := p.enough
    intro a mem
    simp [focus,right] at mem
    omega

theorem limits (t : ℕ) :
    p.program t≤p.b ∧ (p.program t=2 ↔ p.period*p.b ∣ t) := by
  let j := t/p.b
  let i := t%p.b
  have pos : 0<p.b := by have := p.wide; omega
  have div : p.period*p.b ∣ t ↔ i=0 ∧ j%p.period=0 := by
    constructor
    · rintro ⟨k,rfl⟩
      unfold i j
      rw [mul_right_comm, Nat.mul_mod_left,Nat.mul_div_cancel _ pos, Nat.mul_mod_right]
      exact ⟨rfl,rfl⟩
    · rintro ⟨empty,aligned⟩
      have eq := Nat.mod_add_div t p.b
      change i+p.b*j=t at eq
      rw [empty,zero_add,mul_comm] at eq
      rw [← eq]
      exact mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero aligned) _
  obtain ⟨w,eq,good⟩ := p.range j
  rw [div]
  change (p.clock j false).getD i 0 ≤ _ ∧ ((p.clock j false).getD i 0=2 ↔ _)
  have small : i < (p.clock j false).length := by rw [clock_length]; exact Nat.mod_lt _ pos
  rw [eq] at small ⊢
  have := p.wide
  by_cases old : i<(p.front j).length
  · rw [List.getD_append _ _ _ _ old]
    unfold front at old ⊢
    split
    · rename_i start
      rw [if_pos start] at old
      have short : i<2 := old
      interval_cases i <;> simp [start]
      omega
    · rename_i notStart
      rw [if_neg notStart,List.length_replicate] at old
      have zero : i=0 := by omega
      have odd : j%2=1 := by omega
      simp [zero,odd,notStart]
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.length_append] at small
    have rem : i-(p.front j).length<w.length := by omega
    rw [List.getD_eq_getElem _ _ rem]
    have point := good _ (List.getElem_mem rem)
    have skip : i=0 → j%p.period=0 → False := by
      intro zero start
      simp [front,zero,start] at old
    exact ⟨point.1, fun he => (point.2 he).elim, fun h => (skip h.1 h.2).elim⟩

/-- The two deposits of one marked cell. -/
def bump (x : Bool) (i : ℕ) : ℕ :=
  if i=p.h ∨ i=p.h+1 then p.b*x.toNat else 0

theorem digit (j : ℕ) (x : Bool) {i : ℕ} (small : i<p.b) :
    (p.clock j x).getD i 0 = p.program (j*p.b+i) + p.bump x i := by
  rw [p.slice j small]
  have left := p.left_length j
  have both (y : Bool) : (p.left j ++ p.focus j y).length=p.h+2 := by
    simp [focus]; omega
  by_cases tail : p.h+2 ≤ i
  · have out (y : Bool) : (p.clock j y).getD i 0 = (p.right j).getD (i-(p.h+2)) 0 := by
      rw [clock,List.getD_append_right _ _ _ _ (by rw [both]; exact tail),both]
    rw [out,out,bump,if_neg (by omega),add_zero]
  · have start (y : Bool) :
        (p.clock j y).getD i 0 = (p.left j ++ p.focus j y).getD i 0 := by
      rw [clock,List.getD_append _ _ _ _ (by rw [both]; omega)]
    rw [start,start]
    by_cases early : i < (p.left j).length
    · rw [List.getD_append _ _ _ _ early,List.getD_append _ _ _ _ early,
        bump,if_neg (by omega),add_zero]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega)]
      rcases (by omega : i-(p.left j).length=0 ∨ i-(p.left j).length=1 ∨
          i-(p.left j).length=2) with h|h|h
      · rw [h,bump,if_neg (by omega)]
        rfl
      · rw [h,bump,if_pos (by omega)]
        simp [focus]
      · rw [h,bump,if_pos (by omega)]
        simp [focus,add_comm]

end MatrixMortality.Echo.Beacon
