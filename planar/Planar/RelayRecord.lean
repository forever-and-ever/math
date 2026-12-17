import Planar.RelayCard

/-!
# The finite graph of records

A graph edge is a pair of consecutive cards with an actual witness.
The witness is a complete plan. Thus no state with an impossible
continuation is introduced by the finite encoding.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

/-- A frame with live controls. -/
def LiveAt {g : Scale} {target : ℕ} (a : Plan g target) (i : ℕ) := i+lead ≤ a.extent

/-- No arbitrary extra edges between vertices. -/
abbrev Record (g : Scale) (target : ℕ) :=
  {e : Card g target × Card g target // ∃ (a : Plan g target) (i : ℕ),
    a.LiveAt i ∧ e.1 = a.card i ∧ e.2 = a.card (i+1)}

variable {g : Scale} {target i j k : ℕ} {a b : Plan g target} {e f : Record g target}

/-- The edge at a particular position. -/
def record (a : Plan g target) (i : ℕ) (h : a.LiveAt i) : Record g target :=
  ⟨(a.card i,a.card (i+1)),a,i,h,rfl,rfl⟩

/-- Every edge starting a computation has its own initial vertex,
distinct from all incoming vertices. -/
def Begins (e : Record g target) :=
  ∃ a : Plan g target, e.val.1 = a.card 0

/-- This edge does not consume the last active frame. -/
def Owes (e : Record g target) :=
  ∃ (a : Plan g target) (i : ℕ), e.val.1 = a.card i ∧ a.LiveAt (i+1)

/-- A control variable is present at exactly this frame. -/
def Uses (a : Plan g target) (i : ℕ) (e : Record g target) :=
  ∃ h, e = a.record i h

theorem witness (e : Record g target) : ∃ (a : Plan g target) (i : ℕ), a.Uses i e := by
  obtain ⟨p,t,live,l,r⟩ := e.property
  exact ⟨p,t,live,Subtype.ext (Prod.ext l r)⟩

theorem LiveAt.before (h : a.LiveAt i) : i < a.extent := by
  have pos := lead_bounds.1
  unfold LiveAt at h
  omega

theorem LiveAt.earlier (h : a.LiveAt i) (le : j ≤ i) : a.LiveAt j :=
  le_trans (Nat.add_le_add_right le _) h

theorem LiveAt.notShort (h : a.LiveAt i) (high : 180*beat ≤ target) : a.Long := by
  have pos := lead_bounds.1
  unfold LiveAt at h
  exact (a.split high).resolve_right (fun bad => by omega)

theorem long_iff (a : Plan g target) (high : 180*beat ≤ target) :
    a.Long ↔ a.LiveAt 0 := by
  refine ⟨?_,fun h => h.notShort high⟩
  intro h
  have low : lead ≤ 180*spanBeat := by decide
  exact (zero_add _).le.trans (low.trans h)

namespace Uses

variable (w : a.Uses i e)
include w

theorem active : a.LiveAt i := w.choose

theorem source : e.val.1 = a.card i := by obtain ⟨_,rfl⟩ := w; rfl

theorem sink : e.val.2 = a.card (i+1) := by obtain ⟨_,rfl⟩ := w; rfl

theorem unique (v : a.Uses i f) : e = f := by
  obtain ⟨_,rfl⟩ := w
  obtain ⟨_,rfl⟩ := v
  rfl

theorem begins : Begins e ↔ i = 0 := by
  constructor
  · rintro ⟨b,eq⟩
    exact (beginning (w.source.symm.trans eq)).mpr rfl
  · rintro rfl
    exact ⟨a,w.source⟩

theorem owes : Owes e ↔ a.LiveAt (i+1) := by
  constructor
  · rintro ⟨b,j,eq,step⟩
    have here := w.active
    have endAt := endMark (w.source.symm.trans eq) lead_bounds.2.le
    unfold LiveAt at step here ⊢
    omega
  · exact fun h => ⟨a,i,w.source,h⟩

end Uses

/-- At an internal vertex, a legal next record can always be attached
to the existing history, not just matched in isolation. -/
theorem attach (h : a.LiveAt i) (edge : e.val.1 = a.card i) :
    ∃ c : Plan g target, c.Uses i e ∧ (∀ k ≤ i, c.card k = a.card k) ∧
      (∀ k < i, ∀ f, c.Uses k f ↔ a.Uses k f) := by
  obtain ⟨b,j,atB⟩ := witness e
  have eq := edge.symm.trans atB.source
  have live := atB.active
  obtain ⟨c,seam⟩ := unite h.before live.before (center eq)
  have size := seam.length
  unfold LiveAt at live
  have atC : c.LiveAt i := by unfold LiveAt; omega
  have past := seam.past eq
  refine ⟨c,⟨atC,?_⟩,past,?_⟩
  · refine Subtype.ext (Prod.ext (edge.trans (past i le_rfl).symm) ?_)
    exact atB.sink.trans (seam.future eq (Nat.le_succ i) (l := j+1) (by omega)).symm
  · intro k lt f
    have one : c.record k (atC.earlier lt.le) = a.record k (h.earlier lt.le) :=
      Subtype.ext (Prod.ext (past k lt.le) (past (k+1) lt))
    exact ⟨fun u => ⟨_,u.choose_spec.trans one⟩,fun u => ⟨_,u.choose_spec.trans one.symm⟩⟩

end Plan

end Planar.Relay
