import Planar.Settlement

/-! A physical path through the mask yields a run of the fixed counter program. -/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve Locks
variable {g : Gauge} {n m w v c d x y l s : Nat}

theorem Code.unique (a : g.Code n w c) (b : g.Code n v d)
    (small : c≤ramp+goal) (other : d≤ramp+goal) : w=v ∧ c=d := by
  have clear (u : Nat) : g.bias+g.width*u ≡ g.bias [MOD g.width] := by simp
  have eq := (clear w).trans (clear v).symm
  rw [← a,← b] at eq
  have size := g.size
  have space := g.room
  have same := (Nat.ModEq.add_left_cancel' n eq).eq_of_lt_of_lt (by omega) (by omega)
  refine ⟨Nat.eq_of_mul_eq_mul_left g.width_pos ?_,same⟩
  unfold Code at a b
  omega

theorem Code.counter (a : g.Code n (g.level x l) (ramp+c))
    (b : g.Code n (g.level y last) (ramp+goal)) (p : g.site x s l c) :
    x=y ∧ c=goal := by
  obtain ⟨top,right⟩ := bounds p
  obtain ⟨levels,cols⟩ := a.unique b (Nat.add_le_add_left right _) le_rfl
  have tall := lt_trans (by decide : last<limit) g.tall
  have low (z t : Nat) : g.level z t ≡ t [MOD g.slots] := by simp [level]
  have equal : l ≡ last [MOD g.slots] := (low x l).symm.trans (levels.symm ▸ low y last)
  have slot := equal.eq_of_lt_of_lt (top.trans_lt tall) tall
  refine ⟨Nat.eq_of_mul_eq_mul_left (lt_trans (by decide : 0<last) tall) ?_,
    Nat.add_left_cancel cols⟩
  unfold level at levels
  omega

private theorem track (path : Reaches g.program.Step (14*g.bias) m) :
    ∃ n, m=14*n ∧ g.Cursor n := by
  induction path with
  | refl => exact ⟨_,rfl,.path (w := 0) (by simp [Code]) (Locked.axis 0)⟩
  | tail _ step ih =>
    obtain ⟨n,rfl,cursor⟩ := ih
    obtain ⟨op,m,id,good⟩ := step
    refine ⟨m,id,?_⟩
    cases op with
    | slide _ shift =>
      change 14*n=_+14 at shift
      exact cursor.right (by omega) good
    | grow =>
      change 14*n+14*g.width=14*m at id
      rw [show m=n+g.width by omega]
      exact cursor.up (by rwa [show m=n+g.width by omega] at good)
    | contract r _ _ eq _ bill =>
      rw [id] at bill
      exact cursor.pay (read_call eq bill) good

theorem decode (path : Reaches g.program.Step (14*g.bias) (14*g.pack y last goal)) :
    Run y 1 := by
  obtain ⟨n,eq,cursor⟩ := track path
  obtain rfl : g.pack y last goal=n := by omega
  have endAt := g.encode y last (le_refl goal)
  cases cursor with
  | path code lock =>
    have lt := lock.small
    have wrong := (code.unique endAt (by omega) le_rfl).2
    omega
  | comb code p run =>
    obtain ⟨rfl,col⟩ := code.counter endAt p
    cases p with
    | inputLine =>
      have clash := congrArg (·%30) col
      norm_num [input,goal,Nat.mul_mod] at clash
    | bar => omega
    | tooth _ req =>
      have := req.bound
      unfold goal at col
      omega
    | answer => exact run

end Planar.Street.Gauge
