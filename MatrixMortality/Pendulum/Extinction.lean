import MatrixMortality.Pendulum.Round

/-! # Round boundaries and blank padding -/

namespace MatrixMortality.Echo.Beacon
variable (p : Beacon)

theorem extinct_tick (j : ℕ) (x : Bool) (w : List Bool) :
    p.Extinct j (x::w) ↔ p.Extinct (j+1) (w++p.output j x) := by
  refine ⟨fun run => ?_,.tick⟩
  cases run with
  | tick next => exact next
  | blank empty =>
    refine .blank ?_
    cases x with
    | true => simp [nodes] at empty
    | false => simpa [nodes,nodes_append,output] using empty

theorem extinct_round (j : ℕ) (w q : List Bool) :
    p.Extinct j (w++q) ↔ p.Extinct (j+w.length) (q++p.sent j w) := by
  induction w generalizing j q with
  | nil => simp [sent]
  | cons x w ih =>
    rw [List.cons_append,extinct_tick,List.append_assoc,ih,List.append_assoc,
      sent,List.length_cons,show j+1+w.length=j+(w.length+1) by omega]

theorem blank_tail (j z : ℕ) (w : List Bool) (even : (j+w.length)%2=0) :
    p.Extinct j (w++List.replicate (z*p.period) false) ↔ p.Extinct j w := by
  obtain ⟨k,phase⟩ := Nat.dvd_of_mod_eq_zero even
  have extra : (j+(w++List.replicate (z*p.period) false).length)%p.period=(2*k)%p.period := by
    rw [List.length_append,List.length_replicate,← add_assoc,Nat.add_mul_mod_self_right,phase]
  rw [extinct_iff extra,extinct_iff (congrArg (·%p.period) phase),nodes_append,nodes_blank,
    List.append_nil]

theorem extinct_shift (j : ℕ) (w : List Bool) (phase : p.period ∣ j)
    (even : w.length%2=0) : p.Extinct j w ↔ p.Extinct 0 w := by
  have eq (u : List Bool) (i : ℕ) : p.nodes (i+j) u=p.nodes i u := by
    induction u generalizing i with
    | nil => rfl
    | cons x xs ih =>
      have rem : (i+j)%p.period=i%p.period := by
        rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd phase,add_zero,Nat.mod_mod]
      cases x <;> simp only [nodes,rem,show i+j+1=i+1+j by omega,ih]
  obtain ⟨k,len⟩ := Nat.dvd_of_mod_eq_zero even
  have hi : (j+w.length)%p.period=(2*k)%p.period := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd phase,zero_add,Nat.mod_mod,len]
  rw [extinct_iff hi,extinct_iff (by rw [zero_add,len] : (0+w.length)%p.period=(2*k)%p.period)]
  have same := eq w 0
  rw [zero_add] at same
  rw [same]

theorem sent_iff (w : List Bool) (aligned : p.period ∣ w.length) (z y : ℕ) :
    p.Extinct 0 (List.replicate (z*p.period) false ++ p.sent 0 w ++
      List.replicate (y*p.period) false) ↔ p.Extinct 0 w := by
  let v := List.replicate (z*p.period) false ++ p.sent 0 w
  have even : v.length%2=0 := by
    unfold v
    rw [List.length_append,List.length_replicate,Nat.add_mod,Nat.mul_mod,p.even,sent_even]
    simp
  have ev : w.length%2=0 := Nat.mod_eq_zero_of_dvd
    (dvd_trans (Nat.dvd_of_mod_eq_zero p.even) aligned)
  rw [p.blank_tail 0 y v (by rwa [zero_add]),← p.extinct_shift w.length v aligned even]
  have step := p.extinct_round 0 w (List.replicate (z*p.period) false)
  rw [p.blank_tail 0 z w (by rwa [zero_add]),zero_add] at step
  exact step.symm

end MatrixMortality.Echo.Beacon
