import Planar.Tracks

/-! # A finite clock for all the length tests -/

namespace Planar.Shuttle.Scale
open Sieve.Calendar
variable {g : Scale} {n m : Nat}

/-- Retain two residues and a saturated count. -/
abbrev Clock (g : Scale) := Fin 49 × Fin (6*g.stride) × Fin (3*g.charge+2)

theorem fee_high (g : Scale) : 100<g.charge := by
  have := g.enough
  unfold charge; omega

theorem delay_high (g : Scale) : stepSize+100 < g.shift := by
  have high : stagger+stepSize+100≤10000*stepSize := by decide
  have := g.wide
  unfold shift; omega

theorem period_pos (g : Scale) : 0<6*g.stride := by
  have := g.room
  omega

/-- Finite record of an unbounded distance. -/
def dial (g : Scale) (n : Nat) : Clock g :=
  (⟨n%49,by omega⟩,⟨n%(6*g.stride),Nat.mod_lt _ g.period_pos⟩,
    ⟨min n (3*g.charge+1),by omega⟩)

theorem sync (h : g.dial n=g.dial m) : g.dial (n+1)=g.dial (m+1) := by
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h ⊢
  exact ⟨by omega,((show n ≡ m [MOD 6*g.stride] from h.2.1).add_right 1),by omega⟩

private theorem admissible (g : Scale) (n : Nat) : Legal n ↔ Legal (n%(6*g.stride)) := by
  have each (k : Nat) : Legal (n%(6*g.stride)+6*g.stride*k) ↔ Legal (n%(6*g.stride)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,Legal.periodic,ih]
  simpa only [Nat.mod_add_div] using each (n/(6*g.stride))

theorem affordable (g : Scale) (paid : Bool) : trim paid+4<g.charge := by
  have bound : trim paid+4≤10000*stepSize := by cases paid <;> decide
  exact (bound.trans_lt g.wide).trans_le (Nat.le_add_right ..)

theorem entry_eq (h : g.dial n=g.dial m) : Admit n ↔ Admit m := by
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  unfold Admit
  rw [g.admissible n,g.admissible m,h.2.1,show 0<n ↔ 0<m by omega]

theorem delay_eq (q : Mode) (h : g.dial n=g.dial m) : Delay q n ↔ Delay q m := by
  have big := g.fee_high
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  have seven : n%7=m%7 := by omega
  unfold Delay
  rw [show 4<n ↔ 4<m by omega]
  cases q <;> simp [h.1,seven]

theorem signal_eq (q : Mode) (d : Int) (out : Place) (h : g.dial n=g.dial m) :
    g.Signal q n d out ↔ g.Signal q m d out := by
  have big := g.fee_high
  have mod49 : n%49=m%49 := congrArg (fun v => v.1.val) h
  have mod7 : n%7=m%7 := by omega
  have same : min n (3*g.charge+1) = min m (3*g.charge+1) :=
    congrArg (fun v => v.2.2.val) h
  cases q with
  | entry => rw [Signal,Signal,entry_eq h]
  | check => rw [Signal,Signal,mod7]
  | issue paid =>
    have bound := g.affordable paid
    have eq : aim paid n=aim paid m := by
      unfold aim residue
      congr 2
      omega
    rw [Signal,Signal,eq,Charge,Charge,mod7,show 3*g.charge<n ↔ 3*g.charge<m by omega,
      show trim paid+4<n ↔ trim paid+4<m by omega]
  | cycle s =>
    have eq : Timer n ↔ Timer m := by
      have := g.affordable true
      have := g.affordable false
      unfold Timer; omega
    rw [Signal,Signal,show 4<n ↔ 4<m by omega,show (n:Int)%7=(m:Int)%7 by omega,eq]
  | arm | aim | cut => rfl

end Planar.Shuttle.Scale
