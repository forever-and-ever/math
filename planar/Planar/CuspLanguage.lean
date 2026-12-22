import Planar.CuspLoad
import Planar.RelayLanguage

/-! # Finite control on the three physical letters -/

namespace Planar.Cusp
open Shuttle Leg

/-- All paths beginning at the initial label of U2, independently of input. -/
def script : Language Key := {w | Trace 1 w}

deriving instance Fintype for Shuttle.Task
deriving instance Fintype for Leg

private inductive State
  | ready (s : Fin 279)
  | go (t : Fin 279) (r : Task)
  | count (t : Fin 279) (r : Task) (i : Fin 3)
  | clean (b : Bool)
  | adjust
  deriving Fintype

private inductive Label
  | idle
  | move (a : Leg)
  | mark (a : Leg)
  | wipe (b d : Bool)
  | adjust (a : Key)
  deriving Fintype

private def spell : Label → Word
  | .idle => stay
  | .move a => a.plain
  | .mark a => a.ink
  | .wipe b d => scrape b d
  | .adjust a => tune a

private theorem nonempty (a : Label) : spell a ≠ [] := by
  cases a with
  | idle => simp [spell, stay]
  | move a => exact a.plain_ne
  | mark a => exact a.ink_ne
  | wipe b d => exact scrape_ne b d
  | adjust a => exact tune_ne a

private def next (r : Task) (i : Fin 3) : Fin 3 :=
  ⟨(i.val+1)%r.cycle, by
    have bound : 0 < r.cycle ∧ r.cycle ≤ 3 := by cases r <;> decide
    exact (Nat.mod_lt _ bound.1).trans_le bound.2⟩

private theorem count_step (r : Task) (i : Fin 3) (j : ℕ) :
    r.accepts ((next r i).val+j+1) ↔ r.accepts (i.val+(j+1)+1) := by
  unfold Task.accepts next
  simp only [Nat.add_assoc, Nat.mod_add_mod]
  rw [Nat.add_left_comm 1 j]

private inductive Edge : State → Label → State → Prop
  | start {s t : Fin 279} {r} : Order s.val r t.val → Edge (.ready s) .idle (.go t r)
  | halt {s : Fin 279} : s.val = 278 → Edge (.ready s) .idle (.clean true)
  | move {t r} : Edge (.go t r) (.move out) (.go t r)
  | turn {t r} : Edge (.go t r) (.mark out) (.count t r 0)
  | tick {t r i} : Edge (.count t r i) (.move (back r)) (.count t r (next r i))
  | returnTo {t} {i : Fin 3} {r : Task} : r.accepts (i.val+1) →
      Edge (.count t r i) (.mark (back r)) (.ready t)
  | step {b} (d) : Edge (.clean b) (.wipe b d) (.clean b)
  | sweep : Edge (.clean true) .idle (.clean false)
  | done : Edge (.clean false) .idle .adjust
  | adjust (a : Key) : Edge .adjust (.adjust a) .adjust

private def fromState : State → Language Key
  | .ready s => {w | Trace s.val w}
  | .go t r => {w | ∃ l j v, r.accepts (j+1) ∧ Trace t.val v ∧
      w = out.stroke l ++ ((back r).stroke j ++ v)}
  | .count t r i => {w | ∃ j v, r.accepts (i.val+j+1) ∧ Trace t.val v ∧
      w = (back r).stroke j ++ v}
  | .clean b => {w | Wash b w}
  | .adjust => {w | Pad w}

private theorem split (q : State) (a : Key) (w : Word) :
    a :: w ∈ fromState q ↔
      ∃ i t u, Edge q i t ∧ a :: w = spell i ++ u ∧ u ∈ fromState t := by
  constructor
  · intro h
    cases q with
    | ready s =>
      change Trace s.val (a :: w) at h
      generalize eq : s.val = k at h
      generalize a :: w = word at h
      cases h with
      | stop wash => exact ⟨_,_,_,.halt eq,rfl,wash⟩
      | @fire _ t r v l j order bound ok path =>
        rw [← eq] at order
        exact ⟨_,_,_,.start (t := ⟨t,by omega⟩) order,rfl,l,j,v,ok,path,rfl⟩
    | go t r =>
      obtain ⟨l,j,v,ok,path,line⟩ := h
      cases l with
      | zero => exact ⟨_,_,_,.turn,line,j,v,by simpa using ok,path,rfl⟩
      | succ l =>
        rw [stroke, copies_succ, List.append_assoc, List.append_assoc] at line
        exact ⟨_,_,_,.move,line,l,j,v,ok,path,(List.append_assoc ..).symm⟩
    | count t r i =>
      obtain ⟨j,v,ok,path,line⟩ := h
      cases j with
      | zero => exact ⟨_,_,v,.returnTo ok,line,path⟩
      | succ j =>
        rw [stroke, copies_succ, List.append_assoc, List.append_assoc] at line
        exact ⟨_,_,_,.tick,line,j,v,(count_step r i j).mpr ok,path,(List.append_assoc ..).symm⟩
    | clean b =>
      change Wash b (a :: w) at h
      generalize a :: w = word at h
      cases h with
      | done pad => exact ⟨_,_,_,.done,rfl,pad⟩
      | turn tail => exact ⟨_,_,_,.sweep,rfl,tail⟩
      | step _ d tail => exact ⟨_,_,_,.step d,rfl,tail⟩
    | adjust =>
      change Pad (a :: w) at h
      generalize eq : a :: w = word at h
      cases h with
      | nil => exact (List.cons_ne_nil _ _ eq).elim
      | step k pad => exact ⟨_,_,_,.adjust k,rfl,pad⟩
  · rintro ⟨i,t,u,e,line,h⟩
    rw [line]
    cases e with
    | @start s t r order =>
      obtain ⟨l,j,v,ok,path,rfl⟩ := h
      exact Trace.fire l j order (by omega) ok path
    | halt eq =>
      change Trace _ _
      rw [eq]
      exact Trace.stop h
    | move =>
      obtain ⟨l,j,v,ok,path,rfl⟩ := h
      exact ⟨l+1,j,v,ok,path,by simp only [spell,stroke,copies_succ,List.append_assoc]⟩
    | turn =>
      obtain ⟨j,v,ok,path,rfl⟩ := h
      exact ⟨0,j,v,by simpa using ok,path,rfl⟩
    | @tick t r i =>
      obtain ⟨j,v,ok,path,rfl⟩ := h
      exact ⟨j+1,v,(count_step r i j).mp ok,path,by
        simp only [spell,stroke,copies_succ,List.append_assoc]⟩
    | returnTo ok => exact ⟨0,u,ok,h,rfl⟩
    | step d => exact Wash.step _ d h
    | sweep => exact Wash.turn h
    | done => exact Wash.done h
    | adjust k => exact Pad.step k h

theorem regular : script.IsRegular :=
  Relay.regular fromState spell nonempty Edge split (.ready 1)

end Planar.Cusp
