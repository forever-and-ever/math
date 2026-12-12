import MatrixMortality.Pendulum.Entry

/-!
# Retiming a cancelling pair

Every nonempty score starting at row zero begins 2,0,h−1. Move the cancelling
pair to v,0 and compensate in the third wait. Neither the pulses nor
the clock gains change. The case v = −1 pays for the initial cut.
-/

namespace MatrixMortality.Echo.Beacon
open RationalBlock

variable (p : Beacon)

/-- Schedules with the initial synchronizer. -/
def Opens (w : List ℕ) : Prop := ∃ t, w=2::0::(p.h-1)::t

theorem opens_score {xs : List Bool} (live : xs≠[]) : p.Opens (p.score 0 xs) := by
  obtain ⟨x,q,rfl⟩ := List.exists_cons_of_ne_nil live
  have := p.h_big
  simp [Opens,score,clock,left,front,show p.h+1-2=p.h-1 by omega]

theorem Opens.extend {p : Beacon} {w : List ℕ} (h : p.Opens w) (v : List ℕ) :
    p.Opens (w++v) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨t++v,rfl⟩

/-- Move the synchronizer to an ordinary gap. -/
def move (v : ℕ) (w : List ℕ) := v::0::(p.h+1-v)::w.drop 3
/-- Move the synchronizer to the extrapolated gap. -/
def debt (w : List ℕ) := 0::0::(p.h+2)::w.drop 3

variable {p} {w : List ℕ}

theorem Opens.move_length (start : p.Opens w) (v : ℕ) : (p.move v w).length=w.length := by
  obtain ⟨t,rfl⟩ := start
  simp [move]

theorem Opens.debt_length (start : p.Opens w) : (p.debt w).length=w.length := by
  obtain ⟨t,rfl⟩ := start
  simp [debt]

theorem Opens.move_value (start : p.Opens w) {v : ℕ} (small : v≤3) :
    value p.r (p.move v w)=value p.r w + (2-v)*(p.r^2-1) := by
  obtain ⟨t,rfl⟩ := start
  have := p.h_big
  simp [move,value,Nat.cast_sub (by omega : v≤p.h+1),
    Nat.cast_sub (by omega : 1≤p.h)]
  ring

theorem Opens.debt_value (start : p.Opens w) :
    p.bid (p.debt w)=value p.r w+3*(p.r^2-1) := by
  obtain ⟨t,rfl⟩ := start
  have := p.h_big
  simp [debt,bid,value,Nat.cast_sub (by omega : 1≤p.h)]
  ring

theorem Opens.move_pulse (start : p.Opens w) {v : ℕ} (small : v≤3) :
    pulse p.r (p.move v w)=pulse p.r w ∧ gain p.r (p.move v w)=gain p.r w := by
  obtain ⟨t,rfl⟩ := start
  have := p.h_big
  have same : (-p.r)^v * (-p.r)^(p.h+1-v) = (-p.r)^2 * (-p.r)^(p.h-1) := by
    rw [← pow_add,← pow_add,show v+(p.h+1-v)=2+(p.h-1) by omega]
  simp only [move,List.drop_succ_cons,List.drop_zero,pulse,gain_cons,pow_zero]
  constructor
  · linear_combination (1-pulse p.r t)*same
  · linear_combination -gain p.r t*same

theorem Opens.debt_pulse (start : p.Opens w) :
    p.call (p.debt w)=pulse p.r w ∧ p.speed (p.debt w)=gain p.r w := by
  obtain ⟨t,rfl⟩ := start
  have := p.h_big
  have same : (-p.r)^(p.h+2) = (-p.r)*(-p.r)^2 * (-p.r)^(p.h-1) := by
    rw [show (-p.r)*(-p.r)^2=(-p.r)^3 by ring,← pow_add,
      show 3+(p.h-1)=p.h+2 by omega]
  simp only [debt,List.drop_succ_cons,List.drop_zero,call,speed,pulse,gain_cons,pow_zero]
  constructor
  · rw [div_eq_iff (neg_ne_zero.mpr p.nonzero)]
    linear_combination (1-pulse p.r t)*same
  · rw [div_eq_iff (neg_ne_zero.mpr p.nonzero)]
    linear_combination -gain p.r t*same

private theorem tail_small {k : ℕ} (bound : ∀ a ∈ w, a≤2*p.b) (mem : k ∈ w.drop 3) :
    k≤2*p.b := bound k (List.mem_of_mem_drop mem)

theorem debt_small {k : ℕ} (bound : ∀ a ∈ w, a≤2*p.b) (mem : k ∈ p.debt w) :
    k≤2*p.b := by
  have := p.enough
  simp only [debt,List.mem_cons] at mem
  rcases mem with h|h|h|h
  · omega
  · omega
  · omega
  · exact tail_small bound h

theorem move_small {k : ℕ} (bound : ∀ a ∈ w, a≤2*p.b) (mem : k ∈ p.move 3 w) :
    k≤2*p.b := by
  have := p.enough
  simp only [move,List.mem_cons] at mem
  rcases mem with h|h|h|h
  · omega
  · omega
  · omega
  · exact tail_small bound h

end MatrixMortality.Echo.Beacon
