import MatrixMortality.Corner.Controls
import MatrixMortality.Corner.Leaves

/-!
# Erasing the high address

Once the tree has finished, the low part of each address follows the
packet law. The high part cannot reactivate a temporary row.
-/

namespace MatrixMortality.Echo.Plate
variable {α : Type} (p : Plate α) (t : Beat α) (w : List ℕ)

private theorem sweep (v : List ℕ) (k : ℕ) (run : ∀ a ∈ v, 3≤p.low a) :
    (batch ((p.plant t w).fromPhase 1) (delay w+k) v).map p.low =
      batch (p.scatter t 1) k (v.map p.low) := by
  induction v generalizing k with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,batch,batch,List.map_append,p.project t w k a (run _ List.mem_cons_self),
      add_assoc,ih _ (fun x h => run x (List.mem_cons_of_mem _ h))]

private theorem projection (small : ∀ a b, (t a b).length≤2) (k n : ℕ)
    {q : List (Signal α)} {v : List ℕ} (bundle : p.Bundle q (v.map p.low)) :
    Drains ((p.plant t w).fromPhase 1) (delay w+p.width*k) v n ↔
      Drains (p.scatter t 1) (p.width*k) (v.map p.low) n := by
  induction n using Nat.strong_induction_on generalizing k v q with
  | h n ih =>
    by_cases void : v=[]
    · subst v
      constructor
      · intro r; cases r; exact .nil _
      · intro r
        rw [List.map_nil] at r
        cases r
        exact .nil _
    have pos := List.length_pos_of_ne_nil void
    have step := p.sweep t w v (p.width*k) (fun a mem =>
      (bundle.reserved (p.low a) (List.mem_map_of_mem mem)).1)
    have next := bundle.emit 1 t small k
    rw [← step] at next
    have size : v.length=p.width*q.length := by simpa using bundle.size
    rw [Drains.round,Drains.round (k := p.width*k) (q := v.map p.low),
      List.length_map,add_assoc,size,← Nat.mul_add,← step]
    exact exists_congr fun m => and_congr_right fun h =>
      ih m (by omega) (k+q.length) next

theorem tree_iff (small : ∀ a b, (t a b).length≤2) (q : List (Signal α)) (live : q≠[]) :
    Ends ((p.plant t (q.flatMap p.heads)).fromPhase 1) 0 [1] ↔
      Ends (direct (stamp t)) 0 q := by
  let v := q.flatMap p.heads
  have nonempty : v≠[] := List.ne_nil_of_length_pos (by
    rw [heads_size]
    exact Nat.mul_pos p.positive (List.length_pos_of_ne_nil live))
  have start := p.start_bundle q
  have project (n : ℕ) := p.projection t v small 0 n start
  simp only [Nat.mul_zero,add_zero] at project
  rw [p.load t v (p.heads_fit q) nonempty]
  constructor
  · rintro ⟨n,run⟩
    have down := (project n).mp run
    rw [← Nat.mul_zero p.width] at down
    simpa using start.reflect 1 t small down
  · rintro ⟨n,run⟩
    obtain ⟨m,hit⟩ := start.realize 1 t small run
    rw [Nat.mul_zero] at hit
    exact ⟨m,(project m).mpr hit⟩

theorem pair_iff (small : ∀ a b, (t a b).length≤2) (q : List (Signal α)) (live : q≠[]) :
    (∃ w, w≠[] ∧ wordProduct (p.plant t (q.flatMap p.heads)).corner w 0 2=0) ↔
      Ends (direct (stamp t)) 0 q := by
  let b := p.plant t (q.flatMap p.heads)
  have large : 8≤b.period := p.runway.trans (p.fits_span _)
  have phase : (1+b.spark.length)%b.period=(2*0+1)%b.period := by
    rw [b.spark_length,Nat.add_mod_right]
  have first : b.nodes 1 b.spark=[1] := by
    simp [Beacon.spark,Beacon.nodes,Nat.mod_eq_of_lt (by omega : 1<b.period)]
  rw [b.corner_iff large (p.first_fires t _),Beacon.phase_iff phase,first]
  exact p.tree_iff t small q live

end MatrixMortality.Echo.Plate
