import Planar.Signal

/-! # Parsing an arbitrary walk between returns to the hub -/

namespace Planar.Shuttle.Paths

variable {x : Nat} {w v : List Ratio}

theorem pose_append (x : Nat) (u v : List Ratio) :
    pose x (u++v)=pose (pose x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons r u ih => exact ih (r.hop x)

theorem clear_append (x : Nat) (u v : List Ratio) :
    clear x (u++v)=true ↔ clear x u=true ∧ clear (pose x u) v=true := by
  induction u generalizing x with
  | nil => simp [clear,pose]
  | cons r u ih =>
    simp only [List.cons_append,clear,pose,Bool.and_eq_true,ih,and_assoc]

theorem quiet (ok : ordinary x=true) : x≠hub := by
  intro eq
  simp [ordinary,eq] at ok

theorem plain {s p} (ok : ordinary x=true) : x≠notch s p := by
  simp [ordinary] at ok
  cases s <;> cases p <;> tauto

theorem distinct {s p t q} (h : notch s p=notch t q) : s=t ∧ p=q := by
  cases s <;> cases t <;> cases p <;> cases q <;>
    first | exact ⟨rfl,rfl⟩ | revert h; decide

theorem separated (s p) : notch s p≠hub := by
  cases s <;> cases p <;> decide

theorem positive (s p) : 0<(word s p).length := by
  have lead : (stem s p).length=4 := by cases s <;> cases p <;> rfl
  rw [word,List.length_append,lead]
  omega

theorem body (s p) :
    clear hub (stem s p)=true ∧ inner hub (stem s p)=true ∧
    clear (notch s p) (rest s p)=true ∧ inner (notch s p) (rest s p)=true ∧
    forced (notch s p) (rest s p)=true ∧ pose (notch s p) (rest s p)=hub := by
  have h := clean_path s p
  simp only [clean,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem through (s p) : pose hub (word s p)=hub := by
  rw [word,pose_append]
  exact (body s p).2.2.2.2.2

private theorem force (off : x≠hub) (only : forced x v=true) (middle : inner x v=true)
    (allowed : clear x w=true) (ends : pose x w=hub) : ∃ tail, w=v++tail := by
  induction v generalizing x w with
  | nil => exact ⟨w,rfl⟩
  | cons r v ih =>
    cases w with
    | nil => exact (off ends).elim
    | cons t w =>
      simp only [clear,Bool.and_eq_true] at allowed
      simp only [forced,Bool.and_eq_true,Bool.not_eq_true'] at only
      have eq : t=r := by
        have bad : t≠r.other := fun h => by have ok := allowed.1; rw [h,only.1] at ok; contradiction
        cases r <;> cases t <;> first | rfl | exact (bad rfl).elim
      subst t
      cases v with
      | nil => exact ⟨w,rfl⟩
      | cons l v =>
        rw [inner,List.isEmpty_cons,Bool.false_or,Bool.and_eq_true] at middle
        obtain ⟨tail,ht⟩ := ih (quiet middle.1) only.2 middle.2 allowed.2 ends
        exact ⟨tail,congrArg (List.cons r) ht⟩

theorem parse (ne : w≠[]) (allowed : clear hub w=true) (endAt : pose hub w=hub) :
    ∃ s p tail, w=word s p++tail := by
  have low := List.length_pos_iff.mpr ne
  have long : 4≤w.length := Nat.le_of_not_gt (fun h => short low h allowed endAt)
  have cut : w=w.take 4++w.drop 4 := (List.take_append_drop 4 w).symm
  have ok := (clear_append hub (w.take 4) (w.drop 4)).mp (cut ▸ allowed)
  obtain ⟨s,p,h⟩ := identify (show (w.take 4).length=4 by rw [List.length_take,min_eq_left long]) ok.1
  have restOK := ok.2
  rw [h] at restOK
  have last := endAt
  rw [cut,pose_append,h] at last
  obtain ⟨_,_,_,middle,right,_⟩ := body s p
  obtain ⟨tail,split⟩ := force (separated s p) right middle restOK last
  exact ⟨s,p,tail,cut.trans (by rw [h,split,word,List.append_assoc])⟩

end Planar.Shuttle.Paths
