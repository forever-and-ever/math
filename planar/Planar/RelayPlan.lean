import Planar.RelayArrange

/-!
# Packets prescribed by the pulse language

All positions here are frame numbers, before choosing the number of
digits in a frame. Even times are ticks. The terminal adjustment is
at the only odd event time.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

instance packetEq : DecidableEq Packet := by
  intro a b
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => nomatch h)

instance packetAlphabet : Fintype Packet :=
  Fintype.ofList [.start,.earlyPlus,.earlyMinus,.latePlus,.lateMinus,.finish] (by intro a; cases a <;> simp)

/-- Frames in one beat. -/
def spanBeat := 2*beat

/-- Frame of the tick with index i, counting from zero. -/
def instant (i : ℕ) := 2*(i+1)

/-- The type of a single signed prediction. -/
def predict (t : ℕ) (d : ℤ) : Packet :=
  if t < 72*spanBeat then
    if d = 1 then .earlyPlus else .earlyMinus
  else if d = 1 then .latePlus else .lateMinus

/-- An event and its frame number. -/
abbrev Cue := ℕ × Packet

/-- Use no packet at a silent tick. -/
def Reel.cue (r : Reel) (i : ℕ) : List Cue :=
  if (r.note i).digit = 0 then [] else [(instant i,predict (instant i) (r.note i).digit)]

/-- The regular alternatives, the opening removal, and the terminal end. -/
inductive Plan (g : Scale) (target : ℕ)
  | line (r : Reel) (valid : Booked g target r)
  | launch
  | finish

variable {g : Scale} {target i j t : ℕ} {d : ℤ} {r : Reel} {p : Plan g target}
  {a : Packet}

namespace Plan

/-- Frames up to the gate. -/
def extent : Plan g target → ℕ
  | .line r _ => instant r.last
  | .launch => 200*spanBeat
  | .finish => 2*target+1

/-- Packet list, with the possible prediction beyond the gate last. -/
def cues : Plan g target → List Cue
  | .line r _ =>
    (List.range (r.last+1)).flatMap r.cue ++
      if r.later then [(instant r.last + spanBeat, .latePlus)] else []
  | .launch => [(0,.start),(200*spanBeat+2*seed g,.latePlus)]
  | .finish => [(2*target,.lateMinus),(2*target+1,.finish)]

/-- Long plans have an active controller. The only alternative is
a single beat without any packet. -/
def Long (p : Plan g target) := 180*spanBeat ≤ p.extent

theorem split (p : Plan g target) (high : 180*beat ≤ target) :
    p.Long ∨ (p.extent = spanBeat ∧ p.cues = []) := by
  cases p with
  | launch => exact .inl (by simp only [Long,extent]; omega)
  | finish => exact .inl (by simp only [Long,extent,spanBeat]; omega)
  | line r ok =>
    rcases ok.length with len | ⟨len,no,quiet⟩
    · exact .inl (by simp only [Long,extent,instant,spanBeat]; omega)
    · right
      refine ⟨by simp only [extent,instant,spanBeat]; omega,?_⟩
      simp only [cues,no,Bool.false_eq_true,if_false,List.append_nil]
      exact List.flatMap_eq_nil_iff.mpr fun i mem => by
        rw [Reel.cue,if_pos (quiet i (Nat.le_of_lt_succ (List.mem_range.mp mem)))]

theorem floor (p : Plan g target) (high : 180*beat ≤ target) :
    spanBeat ≤ p.extent := by
  rcases p.split high with long | short
  · unfold Long at long
    omega
  · exact short.1.ge

theorem regular {ok : Booked g target r} :
    (t,a) ∈ (line r ok).cues ↔
      (∃ i ≤ r.last, (r.note i).digit ≠ 0 ∧ t = instant i ∧
        a = predict t (r.note i).digit) ∨
      (r.later = true ∧ t = instant r.last+spanBeat ∧ a = .latePlus) := by
  have future : (t,a) ∈ (if r.later then [(instant r.last + spanBeat,Packet.latePlus)] else []) ↔
      r.later = true ∧ t = instant r.last+spanBeat ∧ a = .latePlus := by
    cases r.later <;> simp
  rw [cues,List.mem_append,future]
  refine or_congr_left ?_
  rw [List.mem_flatMap]
  refine exists_congr fun i => ?_
  rw [List.mem_range,Nat.lt_succ_iff,Reel.cue]
  by_cases z : (r.note i).digit = 0
  · simp [z]
  · rw [if_neg z,List.mem_singleton,Prod.mk.injEq]
    exact and_congr_right fun _ => ⟨fun eq => ⟨z,eq.1,eq.1.symm ▸ eq.2⟩,
      fun h => ⟨h.2.1,h.2.1 ▸ h.2.2⟩⟩

theorem unique {b : Packet} (ha : (t,a) ∈ p.cues) (hb : (t,b) ∈ p.cues) : a = b := by
  have pos := beat_pos
  cases p with
  | launch =>
    simp only [cues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha hb
    unfold spanBeat at ha hb
    rcases ha with ⟨eq,rfl⟩|⟨eq,rfl⟩ <;> rcases hb with ⟨f,rfl⟩|⟨f,rfl⟩ <;> first | rfl | omega
  | finish =>
    simp only [cues,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha hb
    rcases ha with ⟨eq,rfl⟩|⟨eq,rfl⟩ <;> rcases hb with ⟨f,rfl⟩|⟨f,rfl⟩ <;> first | rfl | omega
  | line r ok =>
    rcases regular.mp ha with ⟨i,hi,_,ei,rfl⟩ | ⟨_,ei,rfl⟩ <;>
      rcases regular.mp hb with ⟨j,hj,_,ej,rfl⟩ | ⟨_,ej,rfl⟩
    · have same : i = j := by unfold instant at ei ej; omega
      rw [same]
    · simp only [instant,spanBeat] at ei ej; omega
    · simp only [instant,spanBeat] at ei ej; omega
    · rfl

theorem distinct (p : Plan g target) : p.cues.Nodup := by
  cases p with
  | launch | finish => simp [cues]
  | line r ok =>
    have earlier {i : ℕ} {x : Cue} (h : x ∈ r.cue i) : x.1 = instant i := by
      unfold Reel.cue at h
      split at h
      · contradiction
      · rw [List.mem_singleton.mp h]
    have one (i : ℕ) : (r.cue i).Nodup := by unfold Reel.cue; split <;> simp
    rw [cues,List.nodup_append]
    refine ⟨List.nodup_flatMap.mpr ⟨fun i _ => one i,?_⟩,?_,?_⟩
    · refine List.Pairwise.imp ?_ (List.nodup_range (n := r.last+1))
      intro i j ne x l h
      have eq := (earlier l).symm.trans (earlier h)
      unfold instant at eq
      exact ne (by omega)
    · split <;> simp
    · rintro x h _ mem rfl
      obtain ⟨i,inRange,used⟩ := List.mem_flatMap.mp h
      have hi := List.mem_range.mp inRange
      split at mem
      · rw [List.mem_singleton.mp mem] at used
        have eq := earlier used
        change instant r.last+spanBeat = _ at eq
        have := beat_pos
        unfold instant spanBeat at eq
        omega
      · contradiction

end Plan

end Planar.Relay
