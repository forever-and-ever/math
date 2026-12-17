import Planar.RelayRecord

/-!
# Conservation of one record per frame

At most one edge may fire. Each internal vertex balances the current
frame against the preceding one. With no restart, this forces a
prefix that extends to some complete plan even after recording has
ceased.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

variable {g : Scale} {target i j : ℕ} {a b : Plan g target} {e : Record g target}

/-- The compulsory short alternative. -/
def short (g : Scale) (target : ℕ) : Plan g target :=
  let r : Reel := ⟨beat-1,fun k => ⟨.band .reflection,k,0⟩,false⟩
  let ok : Booked g target r := by
    refine ⟨⟨rfl,rfl⟩,fun k _ => ⟨_,k+1,.inl ⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩⟩,?_⟩
    exact .wait ⟨Nat.succ_pos _,show beat-1+1 = beat by have := beat_pos; omega⟩
  .line r ok

theorem short_length (g : Scale) (target : ℕ) : (short g target).extent = spanBeat := by
  change 2*(beat-1+1) = 2*beat
  rw [Nat.sub_add_cancel (show 1 ≤ beat from by decide)]

theorem short_idle (g : Scale) (target i : ℕ) : ¬ (short g target).LiveAt i := by
  rw [LiveAt,short_length]
  have := lead_bounds.1
  omega

/-- Incoming obligations, including the empty history at zero. -/
def Demand (a : Plan g target) (i : ℕ) (v : Card g target) :=
  ∃ j e, i = j+1 ∧ a.Uses j e ∧ Owes e ∧ e.val.2 = v

/-- The current-frame sum at a noninitial vertex. -/
def Supply (u : Set (Record g target)) (v : Card g target) :=
  ∃ e ∈ u, ¬Begins e ∧ e.val.1 = v

/-- The special start sum. -/
def Ignites (u : Set (Record g target)) := ∃ e ∈ u, Begins e

/-- Indicator form of the internal conservation tests. -/
structure Flow (a : Plan g target) (i : ℕ) (u : Set (Record g target)) : Prop where
  single : u.Subsingleton
  balance : ∀ v, Supply u v ↔ a.Demand i v

/-- Legal set of fired edges. -/
def fires (a : Plan g target) (i : ℕ) : Set (Record g target) := {e | a.Uses i e}

theorem demand {v : Card g target} :
    a.Demand i v ↔ i ≠ 0 ∧ a.LiveAt i ∧ v = a.card i := by
  constructor
  · rintro ⟨j,e,rfl,h,need,rfl⟩
    exact ⟨Nat.succ_ne_zero _,h.owes.mp need,h.sink⟩
  · rintro ⟨nz,live,eq⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nz
    let e := a.record j (live.earlier (Nat.le_succ _))
    have edge : a.Uses j e := ⟨_,rfl⟩
    exact ⟨j,e,rfl,edge,edge.owes.mpr live,edge.sink.trans eq.symm⟩

theorem supply {v : Card g target} :
    Supply (a.fires i) v ↔ i ≠ 0 ∧ a.LiveAt i ∧ v = a.card i := by
  constructor
  · rintro ⟨e,h,no,rfl⟩
    have edge : a.Uses i e := h
    exact ⟨mt edge.begins.mpr no,edge.active,edge.source⟩
  · rintro ⟨nz,live,rfl⟩
    have edge : a.Uses i (a.record i live) := ⟨_,rfl⟩
    exact ⟨_,edge,mt edge.begins.mp nz,rfl⟩

theorem flow (a : Plan g target) (i : ℕ) : a.Flow i (a.fires i) :=
  ⟨fun _ h _ k => Uses.unique h k,fun _ => supply.trans demand.symm⟩

theorem ignites (a : Plan g target) (i : ℕ) (high : 180*beat ≤ target) :
    Ignites (a.fires i) ↔ i = 0 ∧ a.Long := by
  constructor
  · rintro ⟨e,h,start⟩
    have edge : a.Uses i e := h
    exact ⟨edge.begins.mp start,edge.active.notShort high⟩
  · rintro ⟨rfl,long⟩
    have edge : a.Uses 0 (a.record 0 ((a.long_iff high).mp long)) := ⟨_,rfl⟩
    exact ⟨_,edge,edge.begins.mpr rfl⟩

variable {u : Set (Record g target)}

private theorem agrees (h : u.Subsingleton) (mem : e ∈ u) (edge : a.Uses i e) :
    a.fires i = u :=
  Set.ext fun _ => ⟨fun other => (edge.unique other) ▸ mem,fun other => (h mem other) ▸ edge⟩

theorem Flow.first (h : a.Flow 0 u) : ∃ p : Plan g target, u = p.fires 0 := by
  by_cases openAt : u.Nonempty
  · obtain ⟨f,mem⟩ := openAt
    obtain ⟨p,k,edge⟩ := witness f
    have time : k = 0 := by
      by_contra late
      have here : Supply u f.val.1 := ⟨f,mem,mt edge.begins.mp late,rfl⟩
      exact (demand.mp ((h.balance _).mp here)).1 rfl
    subst k
    exact ⟨p,(agrees h.single mem edge).symm⟩
  · refine ⟨short g target,Set.ext fun f => ?_⟩
    exact iff_of_false (fun mem => openAt ⟨f,mem⟩) (fun edge =>
      short_idle g target _ (Uses.active edge))

/-- Extending a prefix after frame zero preserves every past record
and, during recording, the entire lookahead at this frame. -/
theorem Flow.advance (h : a.Flow i u) (pos : i ≠ 0) (cold : ¬Ignites u) :
    ∃ c : Plan g target, c.card i = a.card i ∧
      (∀ k < i, c.fires k = a.fires k) ∧ c.fires i = u ∧
      (c = a ∨ c.LiveAt i ∧ a.LiveAt i) := by
  by_cases active : a.LiveAt i
  · have owed : a.Demand i (a.card i) := demand.mpr ⟨pos,active,rfl⟩
    obtain ⟨f,mem,_,source⟩ := (h.balance _).mpr owed
    obtain ⟨c,uses,past,old⟩ := attach active source
    exact ⟨c,past i le_rfl,fun k lt => Set.ext (old k lt),
      agrees h.single mem uses,.inr ⟨uses.active,active⟩⟩
  · refine ⟨a,rfl,fun _ _ => rfl,Set.ext fun f => ?_,.inl rfl⟩
    constructor
    · exact fun edge => (active (Uses.active edge)).elim
    · intro mem
      have lit : Supply u f.val.1 := ⟨f,mem,fun start => cold ⟨_,mem,start⟩,rfl⟩
      exact (active (demand.mp ((h.balance _).mp lit)).2.1).elim

end Plan

end Planar.Relay
