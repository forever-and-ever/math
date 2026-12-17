import Planar.RelayFlow

/-!
# Control bits at prescribed offsets

An event, the start of a long plan, and its end are the only
external sources of control bits. The finite graph can deliver any
one of these at a signed displacement, provided the displaced frame
is always live and within view.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

/-- The two transfers on the challenges and the six event kinds. -/
inductive Call
  | begin | closing | event (a : Packet)
  deriving DecidableEq, Fintype

/-- A projection of the one-hot edge vector. -/
abbrev Driver (g : Scale) (target : ℕ) := Set (Plan.Record g target)

namespace Plan

variable {g : Scale} {target i j : ℕ} {a b : Plan g target}
  {s : Call} {d t u : ℤ} {f : Driver g target}

/-- End and start marks exclude the idle short plan. -/
def On (a : Plan g target) (s : Call) (t : ℤ) : Prop :=
  match s with
  | .begin => a.Long ∧ t = 0
  | .closing => a.Long ∧ t = a.extent
  | .event packet => ∃ r : ℕ, t = r ∧ (r,packet) ∈ a.cues

theorem On.long (h : a.On s t) (high : 180*beat ≤ target) : a.Long := by
  cases s with
  | begin | closing => exact h.1
  | event =>
    obtain ⟨_,_,mem⟩ := h
    exact active high mem

theorem On.bounds (h : a.On s t) (high : 180*beat ≤ target) :
    0 ≤ t ∧ t ≤ (a.extent:ℤ)+2*seed g := by
  cases s with
  | begin | closing => obtain ⟨_,rfl⟩ := h; omega
  | event =>
    obtain ⟨_,rfl,mem⟩ := h
    have frame := (timing high mem).2.1
    omega

/-- Use a source d frames before the call. Negative d is allowed. -/
def feed (s : Call) (d : ℤ) : Driver g target :=
  {e | ∃ (p : Plan g target) (k : ℕ), p.Uses k e ∧ p.On s (k+d)}

/-- The driver has a firing source at this signed frame number. -/
def Sends (a : Plan g target) (f : Driver g target) (t : ℤ) :=
  ∃ i : ℕ, t = i ∧ ∃ e ∈ a.fires i, e ∈ f

/-- A placement may be used in every plan. -/
structure Routed (g : Scale) (target : ℕ) (s : Call) (d : ℤ) : Prop where
  near : - (horizon:ℤ) ≤ d ∧ d ≤ horizon
  room : ∀ (a : Plan g target) (t : ℤ), a.On s t →
    0 ≤ t-d ∧ t-d+lead ≤ a.extent

theorem Sends.active (h : a.Sends f t) : 0 ≤ t ∧ t+lead ≤ a.extent := by
  obtain ⟨_,rfl,_,mem,_⟩ := h
  have live := Uses.active mem
  unfold LiveAt at live
  omega

private theorem visible (same : a.card i = b.card j)
    (near : - (horizon:ℤ) ≤ d ∧ d ≤ horizon)
    (high : 180*beat ≤ target) (live : b.LiveAt j)
    (h : a.On s (i+d)) : b.On s (j+d) := by
  have low := (h.bounds high).1
  have clip := date_eq.mp (label_eq.mp (center same)).2.1
  have long : horizon ≤ cap target := Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have pos : 0 ≤ (j:ℤ)+d := by omega
  obtain ⟨k,eq⟩ := Int.eq_ofNat_of_zero_le low
  obtain ⟨l,eq'⟩ := Int.eq_ofNat_of_zero_le pos
  have view := scan same (k := k) (l := l) (by omega) (by omega) (by omega)
  obtain ⟨_,dateEq,_,_,matchAt,last⟩ := label_eq.mp view
  rw [eq] at h
  rw [eq']
  cases s with
  | begin =>
    have atZero := (h.2 : (k:ℤ) = 0)
    have time := date_eq.mp dateEq
    unfold cap at time
    exact ⟨live.notShort high,show (l:ℤ) = 0 by omega⟩
  | closing =>
    have atEnd := (h.2 : (k:ℤ) = a.extent)
    exact ⟨live.notShort high,congrArg Nat.cast (last.mp (by omega))⟩
  | event x =>
    obtain ⟨v,ev,pin⟩ := h
    have id : v = k := by omega
    exact ⟨l,rfl,(matchAt x).mp (id ▸ pin)⟩

theorem Routed.correct (h : Routed g target s d) (high : 180*beat ≤ target) :
    a.Sends (feed s d) t ↔ a.On s (t+d) := by
  constructor
  · rintro ⟨n,rfl,e,here,b,j,there,on⟩
    have w : a.Uses n e := here
    exact visible (there.source.symm.trans w.source) h.near high w.active on
  · intro on
    have space := h.room a _ on
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
    have live : a.LiveAt n := by unfold LiveAt; omega
    have uses : a.Uses n (a.record n live) := ⟨_,rfl⟩
    exact ⟨n,rfl,_,uses,a,n,uses,on⟩

theorem Sends.start (high : 180*beat ≤ target) :
    a.Sends {e | Begins e} t ↔ a.On .begin t := by
  constructor
  · rintro ⟨n,rfl,e,here,first⟩
    obtain ⟨rfl,long⟩ := (a.ignites n high).mp ⟨_,here,first⟩
    exact ⟨long,rfl⟩
  · rintro ⟨long,rfl⟩
    exact ⟨0,rfl,(a.ignites 0 high).mpr ⟨rfl,long⟩⟩

end Plan

end Planar.Relay
