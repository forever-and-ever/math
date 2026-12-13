import Planar.Tracks

/-! # A finite clock for all the length tests -/

namespace Planar.Shuttle.Scale
open Sieve.Calendar
variable {g : Scale} {n m : Nat}

/-- All arithmetic gaps end well after a reflection could occur. -/
theorem beat_pos : 4<beat := by decide
theorem beat_phase : beat%82=41 := by decide

theorem tall (g : Scale) : 1000*stepSize<g.shift := by
  have high : stagger+1000*stepSize≤10000*stepSize := by decide
  have := g.wide
  unfold shift; omega

theorem deep (g : Scale) (m : Nat) : 4*beat<g.addr m := by
  have := g.tall
  unfold addr beat; omega

theorem fee_bounds (long : Bool) : 4*beat<fee long ∧ fee long<10000*stepSize := by
  cases long <;> decide

theorem floor_high (g : Scale) : g.addr 0<g.floor ∧ 10000*stepSize<g.floor := by
  have := g.wide
  have := stepSize_pos
  unfold addr floor shift charge; omega

/-- The period checks the length; the saturated value handles all lower bounds. -/
abbrev Clock (g : Scale) := Fin 82 × Fin (41*(6*g.stride)) × Fin (g.floor+2)

theorem period_pos (g : Scale) : 0<41*(6*g.stride) := by
  have := g.room; omega

/-- Finite record of an unbounded distance. -/
def dial (g : Scale) (n : Nat) : Clock g :=
  (⟨n%82,by omega⟩,⟨n%(41*(6*g.stride)),Nat.mod_lt _ g.period_pos⟩,
    ⟨min n (g.floor+1),by omega⟩)

theorem sync (h : g.dial n=g.dial m) : g.dial (n+1)=g.dial (m+1) := by
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h ⊢
  exact ⟨by omega,((show n ≡ m [MOD 41*(6*g.stride)] from h.2.1).add_right 1),by omega⟩

private theorem admissible (g : Scale) (n : Nat) : Legal n ↔ Legal (n%(6*g.stride)) := by
  have each (k : Nat) : Legal (n%(6*g.stride)+6*g.stride*k) ↔ Legal (n%(6*g.stride)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,Legal.periodic,ih]
  simpa only [Nat.mod_add_div] using each (n/(6*g.stride))

theorem accepted (h : g.dial n=g.dial m) (ok : g.Accept n) : g.Accept m := by
  obtain ⟨j,rfl,pos,legal⟩ := ok
  have high := g.floor_high.1
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  have has : ∃ k, m=g.addr k ∧ 0<k := by
    refine ⟨(m-g.addr 0)/41,?_⟩
    unfold addr at h high ⊢
    omega
  obtain ⟨k,rfl,low⟩ := has
  have eq : g.addr j ≡ g.addr k [MOD 41*(6*g.stride)] := h.2.1
  have same : j ≡ k [MOD 6*g.stride] :=
    Nat.ModEq.add_right_cancel' g.shift (Nat.ModEq.mul_left_cancel' (by decide : 41≠0)
      (Nat.ModEq.add_right_cancel' 504 eq))
  refine ⟨k,rfl,low,?_⟩
  rw [g.admissible j] at legal
  rwa [g.admissible k,← show j%(6*g.stride)=k%(6*g.stride) from same]

theorem delay_eq (q : Mode) (h : g.dial n=g.dial m) : Delay q n ↔ Delay q m := by
  have high := g.floor_high.1
  have big := g.deep 0
  have := beat_pos
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  have dist : ((n-(beat+1):Nat):Int)%82=((m-(beat+1):Nat):Int)%82 := by omega
  have gap : (n-(beat+1))%41=(m-(beat+1))%41 := by omega
  unfold Delay Wait
  rw [show n=1 ↔ m=1 by omega,show n=2*beat+1 ↔ m=2*beat+1 by omega,
    show n=beat+1 ↔ m=beat+1 by omega,show beat+1≤n ↔ beat+1≤m by omega,
    show 4*beat<n-(beat+1) ↔ 4*beat<m-(beat+1) by
      have := g.floor_high.2; unfold beat; omega]
  cases q <;> simp only [dist,gap]

theorem signal_eq (q : Mode) (d : Int) (out : Place) (h : g.dial n=g.dial m) :
    g.Signal q n d out ↔ g.Signal q m d out := by
  have live : g.Accept n ↔ g.Accept m := ⟨accepted h,accepted h.symm⟩
  have high := g.floor_high
  have big := g.deep 0
  simp only [dial,Prod.mk.injEq,Fin.mk.injEq] at h
  have clock : Timer n ↔ Timer m := by
    have := (fee_bounds false).2
    have := (fee_bounds true).2
    unfold Timer; omega
  unfold Signal
  rw [show 4*beat<n ↔ 4*beat<m by omega]
  cases q <;> simp only [Exit,live,h.1,clock,show g.floor<n ↔ g.floor<m by omega,
    show (n:Int)%82=(m:Int)%82 by omega,show (n:Int)%41=(m:Int)%41 by omega,
    show (n:Int)%2=(m:Int)%2 by omega,show n%41=m%41 by omega]

end Planar.Shuttle.Scale
