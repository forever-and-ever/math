import Planar.Stripe

/-! # No write can start within reach of the guard -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {n : Nat} {l : List Int} {x : R} {c : Int}

private theorem plain {d : Int} (short : (d::l).length ≤ m.graph.reach)
    (fields : Every Mild (d::l)) (ok : 0≤c ∧ c≤201) (bound : |x|≤1000)
    (guard : ¬grain^(d::l).length ∣ pack (d::l) x c) (run : m.Read z n (pack (d::l) x c)) :
    (Bit (d+c) ∧ m.Read z n (pack l x c)) ∨
      (d+c=0 ∧ m.Read z n (pack l x c+m.graph.lens.pen)) := by
  have v := fields d (List.mem_cons_self ..)
  have low := pack_bound (l := l) (fun a h => fields a (List.mem_cons_of_mem _ h)) ok bound (by norm_num)
  rw [pack] at run guard
  rcases run.inspect (by rw [abs_le]; unfold Mild at v; omega) (low.trans (by norm_num)) with
    p|⟨b,k,lt,next⟩|⟨yes,k,lt,next⟩
  · have fits : (d::l).length ≤ m.graph.hall := by unfold Graph.hall; omega
    exact (guard ((pow_dvd_pow grain fits).trans p.quiet)).elim
  · exact .inl ⟨b,next.weaken lt.le⟩
  · exact .inr ⟨yes,next.weaken lt.le⟩

/-- Each write adds one to the entire remaining prefix. A further write
needs a zero, so at most 201 overlapping writes need consideration. -/
theorem Read.pass (short : (l++[1]).length≤m.graph.reach)
    (fields : Every Mild (l++[1])) (ok : 0≤c ∧ c≤201) (small : |x|≤500+2*(c:R))
    (run : m.Read z n (pack (l++[1]) x c)) :
    c=0 ∧ Every Bit (l++[1]) ∧ m.Read z n (1+grain*x) ∧ m.Read z n x := by
  induction l generalizing c x with
  | nil =>
    have bound : |x|≤1000 := by
      have hi : (c:R)≤201 := by exact_mod_cast ok.2
      linarith only [small,hi]
    have no := visible fields ok x
    rw [List.nil_append] at short fields no run ⊢
    rcases plain short fields ok bound no run with ⟨b,rest⟩|⟨bad,_⟩
    · obtain rfl : c=0 := by unfold Bit at b; omega
      exact ⟨rfl,by simp [Every,Bit],by simpa [pack] using run,rest⟩
    · omega
  | cons d l ih =>
    have bound : |x|≤1000 := by
      have hi : (c:R)≤201 := by exact_mod_cast ok.2
      linarith only [small,hi]
    have no := visible fields ok x
    rw [List.cons_append] at short fields no run ⊢
    have fit : (l++[1]).length≤m.graph.reach-1 := by rw [List.length_cons] at short; omega
    have tail := List.forall_mem_cons.mp fields
    rcases plain short fields ok bound no run with ⟨b,rest⟩|⟨zero,rest⟩
    · obtain ⟨rfl,bits,out⟩ := ih (by omega) tail.2 ok small rest
      exact ⟨rfl,List.forall_mem_cons.mpr ⟨by simpa using b,bits⟩,out⟩
    · rw [m.graph.pen,biased _ _ _ _ fit] at rest
      have may : 0≤c+1 ∧ c+1≤201 := by
        have : -200≤d := tail.1.1
        omega
      have bigger : 500+2*(c:R)+2≤500+2*(↑(c+1:Int):R) := by push_cast; linarith
      have bad := (ih (by omega) tail.2 may
        (cap_add small (stripe_bound m.graph.ink_small _) bigger) rest).1
      omega

theorem Win.write (bits : Every Bit l) (win : m.Win z x) : m.Win z (pack l x 0) := by
  induction l with
  | nil => exact win
  | cons d l ih =>
    rw [pack,add_zero]
    exact bit (bits d (List.mem_cons_self ..)) (ih fun a h => bits a (List.mem_cons_of_mem _ h))

theorem Win.zeros (k : Nat) (win : m.Win z x) : m.Win z (grain^k*x) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simpa only [pow_succ',Int.cast_zero,zero_add,mul_assoc] using bit (.inl (rfl : (0:Int)=0)) ih

end
end Planar.Prism.Machine
