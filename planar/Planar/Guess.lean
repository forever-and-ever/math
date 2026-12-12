import Planar.Guard

/-!
# Two uses of one guess

The digit ink represents a blank in the chart Q. At every such blank
one may rotate, or read seven blanks and make the split. The table
codes 1000 and 120 must not be allowed to interrupt the scan.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- No table command or terminal signature can begin one step before v. -/
def Shield (v : Vec2) : Prop :=
  ∃ ds, Window v ds ∧ Window.fits (ink::ds) Key.stop = false ∧ enabled (ink::ds) = [.one]

/-- A leading digit that itself excludes both table patterns. -/
abbrev Plain (d : Int) : Prop :=
  (¬ P ∣ d-ink) ∧ Window.fits [ink,d] Key.stop = false ∧ enabled [ink,d] = [.one]

theorem Plain.shield {d : Int} {v : Vec2} (p : Plain d) (s : Sees v d) : Shield v :=
  ⟨[d], .cons s (.refl _) (.nil _), p.2⟩

/-- The unsplit input with k blanks before its first marker. -/
def track (s D B : Int) (k : Nat) := wire Q s (P^(k+1)*D) B

theorem track_step (s D B : Int) (k : Nat) :
    SameLine ((Pipe.cut ink).act (track s D B (k+1))) (track s D B k) := by
  rw [track, wire, Pipe.cut_act, track, wire, ink_def]
  exact scaled (s := P) (by decide) (by rw [pow_succ' P (k+1)]; ring) rfl

theorem track_sees (s D : Int) {B : Int} (u : ¬P ∣ B) (k : Nat) :
    Sees (track s D B (k+1)) ink := by
  rw [track, pow_succ' P (k+1), mul_assoc]
  have see := wire_zero Q s u (dvd_mul_of_dvd_left (power_hit (Nat.succ_pos k)) D)
  obtain ⟨x,y,hy,h,eq⟩ := see
  refine ⟨x,y,hy,?_,eq⟩
  rw [ink_def, show x-Q*(1-P)*y=x-Q*y+P*(Q*y) by ring]
  exact dvd_add h (dvd_mul_right _ _)

theorem track_head {s d D B : Int} (unit : ¬P ∣ B) (stamp : P ∣ D-d*B) :
    Sees (track s D B 0) (Q+s*d) := by
  rw [track, pow_one]
  exact wire_sees Q s unit rfl stamp

namespace Test
variable (t : Test) {s D B : Int} {k n : Nat}

private theorem before (unit : ¬P ∣ B) (safe : Shield (track s D B 0))
    (hit : t.reader.Hit n (track s D B (k+1))) :
    ∃ a ∈ [Key.one, .split], ∃ m < n, t.reader.Hit m ((t.reader.deck.tile a).act
      (track s D B (k+1))) := by
  have see := track_sees s D unit k
  cases k with
  | zero =>
    obtain ⟨ds,win,no,one⟩ := safe
    rcases t.options (.cons see (track_step _ _ _ _) win) hit with bad | ⟨a,ha,rest⟩
    · exact False.elim (by simp [no] at bad)
    · exact ⟨a,by simp [one] at ha; simp [ha],rest⟩
  | succ k =>
    have win : Window (track s D B (k+1+1)) [ink,ink] :=
      .cons see (track_step _ _ _ _) (.cons (track_sees _ _ unit k) (.refl _) (.nil _))
    rcases t.options win hit with bad | h
    · exact False.elim (Bool.false_ne_true bad.1)
    · exact h

private theorem readBlanks (unit : ¬P ∣ B) {d : Int} (stamp : P ∣ D-d*B)
    (mark : ¬P ∣ Q+s*d-ink) (l : Nat) (f : Pipe)
    (hit : t.reader.Hit n ((Pipe.read (List.replicate l ink) f).act (track s D B k))) :
    l ≤ k ∧ t.reader.Hit n (f.act (track s D B (k-l))) := by
  induction l generalizing k with
  | zero => exact ⟨Nat.zero_le _,hit⟩
  | succ l ih =>
    rw [List.replicate_succ, Pipe.read, Pipe.chain_act] at hit
    cases k with
    | zero =>
      have see := track_head (s := s) unit stamp
      have nz := (Pipe.cut ink).nz see.live.1
      let rest := Pipe.read (List.replicate l ink) f
      exact False.elim (mark (see.cut.mp (rest.back nz (hit.live (rest.nz nz)))))
    | succ k =>
      obtain ⟨le,win⟩ := ih (k := k) (hit.transfer (Pipe.congruent _ (track_step _ _ _ _)))
      exact ⟨by omega, by simpa using win⟩

private theorem blanks (l : Nat) (f : Pipe) :
    SameLine ((Pipe.read (List.replicate l ink) f).act (track s D B (k+l)))
      (f.act (track s D B k)) := by
  induction l with
  | zero => exact .refl _
  | succ l ih =>
    rw [List.replicate_succ, Pipe.read, Pipe.chain_act, ← Nat.add_assoc]
    exact (Pipe.congruent _ (track_step s D B (k+l))).trans ih

/-- The second chart has been removed, and a wait of length j has been consumed. -/
def leave (s D B : Int) (m : Nat) :=
  t.run ((Pipe.port (3*C) 0 G (-1) (by decide) (by decide)).act (ray s (P^m*D) B))

/-- Make either guess while the marker is still ahead. -/
def bids (s D B : Int) (k : Nat) : Flow :=
  ⟨∃ j, 7 ≤ j ∧ j < k ∧ (t.leave s D B (k-j)).succeeds,
   fun l => ∃ j, 7 ≤ j ∧ j < k ∧ (t.leave s D B (k-j)).within l⟩


private theorem leave_eq (k : Nat) :
    t.run ((Key.split.action t.board).act (track s D B k)) =
    t.leave s D B (k+1) := by
  rw [Key.action, Pipe.chain_act, track, Pipe.shift_wire, add_neg_cancel]
  rfl

theorem guess {d : Int} (unit : ¬P ∣ B) (stamp : P ∣ D-d*B)
    (mark : ¬P ∣ Q+s*d-ink) (safe : Shield (track s D B 0)) (k : Nat) :
    t.run (track s D B k) ⤳ fork (t.run (track s D B 0)) (t.bids s D B (k+1)) := by
  constructor
  · intro n hit
    induction k generalizing n with
    | zero => exact .inl hit
    | succ k ih =>
      obtain ⟨a,ha,m,lt,rest⟩ := t.before unit safe hit
      rcases List.mem_cons.mp ha with rfl | h
      · rw [t.rotate (Or.inr (Or.inl rfl))] at rest
        rcases ih m (rest.transfer (track_step s D B k)) with done | ⟨j,p,l,win⟩
        · exact .inl (Reader.Hit.weaken lt.le done)
        · right
          refine ⟨j+1, by omega, by omega, ?_⟩
          rw [Nat.succ_sub_succ_eq_sub]
          exact Reader.Hit.weaken lt.le win
      · obtain rfl : a = .split := List.mem_singleton.mp h
        have split := t.readBlanks unit stamp mark 7 (Key.split.action t.board) rest
        right
        refine ⟨7, le_rfl, by have := split.1; omega, ?_⟩
        rw [show k+1+1-7=k+1-7+1 by have := split.1; omega, ← t.leave_eq]
        exact Reader.Hit.weaken lt.le split.2
  · have again (i j : Nat) (h : (t.run (track s D B i)).succeeds) :
        (t.run (track s D B (i+j))).succeeds := by
      induction j with
      | zero => exact h
      | succ j ih =>
        exact t.send (a := .one) (by
          rw [t.rotate (Or.inr (Or.inl rfl))]
          exact track_step _ _ _ _) ih
    rintro (done | ⟨j,lo,hi,win⟩)
    · simpa using again 0 k done
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ k)
      rw [show j+i+1-j=i+1 by omega, ← t.leave_eq] at win
      rw [show j+i=i+7+(j-7) by omega]
      exact again (i+7) (j-7) (t.send (a := .split) (blanks 7 _) win)

end Test
end Planar.Sieve
