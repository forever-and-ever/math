import Planar.Tracks

/-! # A finite clock for all the length tests -/

namespace Planar.Shuttle.Scale
open Sieve.Calendar
variable {g : Scale} {n m : Nat}

/-- Retain two residues and a saturated count. -/
abbrev Clock (g : Scale) := Fin 7 × Fin (6*g.stride) × Fin (2*g.charge+2)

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
  (⟨n%7,by omega⟩,⟨n%(6*g.stride),Nat.mod_lt _ g.period_pos⟩,
    ⟨min n (2*g.charge+1),by omega⟩)

theorem sync (h : g.dial n=g.dial m) : g.dial (n+1)=g.dial (m+1) := by
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h ⊢
  exact ⟨by omega,((show n ≡ m [MOD 6*g.stride] from h.2.1).add_right 1),by omega⟩

private theorem admissible (g : Scale) (n : Nat) : Legal n ↔ Legal (n%(6*g.stride)) := by
  have each (k : Nat) : Legal (n%(6*g.stride)+6*g.stride*k) ↔ Legal (n%(6*g.stride)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,Legal.periodic,ih]
  simpa only [Nat.mod_add_div] using each (n/(6*g.stride))

theorem entry_eq (paid : Bool) (h : g.dial n=g.dial m) : g.Admit paid n ↔ g.Admit paid m := by
  have big := g.fee_high
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  unfold Admit
  rw [g.admissible n,g.admissible m,h.2.1]
  have pos : 0<n ↔ 0<m := by omega
  have high : 2*g.charge<n ↔ 2*g.charge<m := by omega
  rw [pos,high,show (n+g.charge)%7=(m+g.charge)%7 by omega]

theorem delay_eq (q : Mode) (h : g.dial n=g.dial m) : Delay q n ↔ Delay q m := by
  have big := g.fee_high
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  unfold Delay
  rw [show 4<n ↔ 4<m by omega]
  cases q <;> simp [h.1]

theorem signal_eq (q : Mode) (d : Int) (out : Place) (h : g.dial n=g.dial m) :
    g.Signal q n d out ↔ g.Signal q m d out := by
  have big := g.fee_high
  have mod7 : n%7=m%7 := congrArg (fun v => v.1.val) h
  have high : 4<n ↔ 4<m := by
    have same : min n (2*g.charge+1) = min m (2*g.charge+1) :=
      congrArg (fun v => v.2.2.val) h
    omega
  cases q with
  | entry paid => rw [Signal,Signal,entry_eq paid h]
  | check => rw [Signal,Signal,mod7]
  | cycle s =>
    rw [Signal,Signal,high,show (n:Int)%7=(m:Int)%7 by omega]
  | arm | cut => rfl

end Planar.Shuttle.Scale
