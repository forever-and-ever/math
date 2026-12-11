import Planar.SmallArithmetic

/-! One ordinary residue scan selects all six arithmetic calls. -/

namespace Planar.Small
open Mortality Mortality.Compiler FixedAllocation Tape Store
open Planar.Network (play point_nz Live zeros shifts match_tag)
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem exit_bound (o : Store.O) : O.input o<totalPhaseCount := by cases o <;> decide

theorem residue_guard (o : Store.O) (n : Nat) :
    (R.call o).mask.allowed (n%period)=true ↔ n%Q=o.residue := by
  cases o <;> simp [R.mask,R.test,period,Store.O.residue,Store.O.color,Q,C,H,last] <;> omega

theorem tail_spec (o : Store.O) : tailZeros o+1=o.residue ∧ o.residue<Q := by cases o <;> decide

private theorem dispatch_only {x : Atom} (h : x.role=.dispatching) :
    x=.turn ∨ ∃ o, x=.exitOp o := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> contradiction

theorem exit_action (o : Store.O) {z n : Nat} {v : Vec2} {r : Block}
    (h : Live (exitWord o ++ r) (point dispatch z n) v) :
    z=tailZeros o ∧ o.fee≤n ∧ SameLine (play (exitWord o) (point dispatch z n))
      (point (O.input o) (n-o.fee) (n-o.fee)) := by
  have hq : dispatch<totalPhaseCount := by decide
  let q := dispatch
  let t := O.input o
  let k := tailZeros o
  let zs := List.replicate k (letter q q 0 0 0)
  let sh := List.replicate o.fee (letter t t 0 1 (-1))
  have path : Live (zs ++ (letter q t 1 0 0 :: (sh ++ r))) (point q z n) v := by
    simpa only [exitWord, List.append_assoc, List.cons_append, List.nil_append] using h
  have count := zeros q z n k hq
  have le := count.2 path.prefix
  have mid := path.rest (count.1 le) (point_nz _ _ _)
  have digitEq := (match_tag (l := letter q t 1 0 0) hq hq (by simp [letter,ReservedDigit]) mid.inside).2
  have eq : z=k := by cases hzk : z-k <;> simp [digit,hzk,letter] at digitEq ; omega
  have atMarker : z-k=0 := by omega
  rw [atMarker] at mid
  have markerPath : Live ([letter q t 1 0 0] ++ (sh++r)) (point q 0 n) v := mid
  have after := markerPath.rest (marker q t n) (point_nz _ _ _)
  have lowers := shifts t n o.fee (exit_bound _)
  have enough := lowers.2 after.prefix
  refine ⟨eq, enough, ?_⟩
  have first : SameLine (play zs (point q z n)) (point q 0 n) := atMarker ▸ count.1 le
  exact physicalWordAction_append_sameLine _ _ _
    (physicalWordAction_append_sameLine _ _ [letter q t 1 0 0] first (marker q t n)) (lowers.1 enough)

private theorem dispatch_read {z n g : Nat} {w : List Atom} (p : Trace w (point dispatch z n) g) :
    ∃ (o : Store.O) (r : List Atom), z%Q=tailZeros o ∧ o.fee≤n ∧ r.length<w.length ∧
      Trace r (point (O.input o) (n-o.fee) (n-o.fee)) g := by
  induction w generalizing z with
  | nil => exact False.elim ((by decide : role dispatch≠.bound .high) (p.nilRole (by decide) (tagged _ _ _)))
  | cons x xs ih =>
    have h := (p.matching (by decide : dispatch<totalPhaseCount) (tagged _ _ _)).1
    rw [show role dispatch=.dispatching by decide] at h
    rcases dispatch_only h.symm with rfl | ⟨o,rfl⟩
    · have run := zeros dispatch z n Q (by decide)
      have le := run.2 p.live.prefix
      obtain ⟨o,r,eq,fee,short,after⟩ := ih (p.peel (run.1 le) (point_nz _ _ _))
      exact ⟨o,r,by unfold Q at le eq ⊢; omega,fee,by simp;omega,after⟩
    · obtain ⟨eq,fee,act⟩ := exit_action o p.live
      have sz := tail_spec o
      exact ⟨o,xs,eq ▸ Nat.mod_eq_of_lt (by omega),fee,by simp,p.peel act (point_nz _ _ _)⟩

theorem parse_dispatch {n g : Nat} {w : List Atom} (p : Trace (.select::w) (point (phase .high) n n) g) :
    ∃ o : Store.O, (R.call o).mask.allowed (n%period)=true ∧ Nonempty (Read (.call o) n (w.length+1) g) := by
  cases n with
  | zero =>
    have bad := (p.matching (phase_ok .high).2 (tagged _ _ _)).2
    norm_num [digit,Atom.digit] at bad
  | succ n =>
    obtain ⟨o,r,eq,fee,short,after⟩ := dispatch_read (p.peel (zero _ _ _ _) (point_nz _ _ _))
    have t := tail_spec o
    exact ⟨o,(residue_guard o _).2 (by unfold Q at eq t ⊢;omega),⟨⟨fee,r,by omega,after⟩⟩⟩

private theorem exit_send (o : Store.O) {n : Nat} (fee : o.fee≤n) :
    Sends (point dispatch (tailZeros o) n) (point (O.input o) (n-o.fee) (n-o.fee)) := by
  have first := (zeros dispatch (tailZeros o) n (tailZeros o) (by decide)).1 (Nat.le_refl _)
  rw [Nat.sub_self] at first
  have second := physicalWordAction_append_sameLine codingPrime _ [letter dispatch (O.input o) 1 0 0] first
    (marker dispatch (O.input o) n)
  exact send (x := .exitOp o) trivial (physicalWordAction_append_sameLine codingPrime _ _ second
    ((shifts _ n _ (exit_bound o)).1 fee))

private theorem turns (k tail n : Nat) :
    Sends (point dispatch (k*Q+tail) n) (point dispatch tail n) := by
  induction k with
  | zero => simpa using Sends.refl (point dispatch tail n)
  | succ k ih =>
    have len : Q≤(k+1)*Q+tail := by rw [Nat.succ_mul];omega
    have act := (zeros dispatch ((k+1)*Q+tail) n Q (by decide)).1 len
    rw [show (k+1)*Q+tail-Q=k*Q+tail by rw [Nat.succ_mul];omega] at act
    exact (send (x := .turn) trivial act).chain ih

theorem emit_dispatch (o : Store.O) {n : Nat} (hn : 0<n)
    (ok : (R.call o).mask.allowed (n%period)=true) (fee : o.fee≤n) :
    Sends (point (phase .high) n n) (point (O.input o) (n-o.fee) (n-o.fee)) := by
  cases n with
  | zero => omega
  | succ n =>
    have rem := (residue_guard o _).1 ok
    have t := tail_spec o
    have eq : n = (n/Q)*Q+tailZeros o := by unfold Q at rem t ⊢; omega
    have move := turns (n/Q) (tailZeros o) (n+1)
    rw [←eq] at move
    exact (send (x := .select) trivial (zero _ _ _ _)).chain (move.chain (exit_send _ fee))

end Planar.Small
