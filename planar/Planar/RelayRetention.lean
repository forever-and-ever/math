import Planar.RelayCasting

/-!
# Everything already promised by a record
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Grid.Retains

variable {p q : Plan g target} {n k : ℕ} (h : Retains p q n)
include h

theorem previous (high : 180*beat ≤ target) : p.grid.Follows q n :=
  Follows.copy (p := p) (x := p.grid) (fun _ _ _ _ => rfl) high
    (fun i lt => (h.past i lt).symm)

theorem enough (high : 180*beat ≤ target) (old : n < p.extent) : n < q.extent := by
  by_cases zero : n = 0
  · rw [zero]
    exact q.size high
  · rcases h.suffix zero with rfl|⟨live,_⟩
    · exact old
    · exact live.before

theorem label (pos : n ≠ 0) (le : k ≤ n+Plan.horizon) : p.label k = q.label k := by
  rcases le_or_gt n k with after|before
  · exact Plan.forward (h.look pos).symm after le rfl
  · rcases h.suffix pos with rfl|⟨_,live⟩
    · rfl
    · let e := p.record k (live.earlier before.le)
      have own : p.Uses k e := ⟨_,rfl⟩
      have other : q.Uses k e := by
        change e ∈ q.fires k
        rw [h.past k before]
        exact own
      exact Plan.center (own.source.symm.trans other.source)

theorem style (pos : n ≠ 0) : p.style = q.style :=
  (Plan.label_eq.mp (Plan.center (h.look pos).symm)).1

theorem endAt (pos : n ≠ 0) (le : k ≤ n+Plan.horizon) :
    k = p.extent ↔ k = q.extent := (Plan.label_eq.mp (h.label pos le)).2.2.2.2.2

theorem cues (pos : n ≠ 0) (le : k ≤ n+Plan.horizon) (a : Packet) :
    (k,a) ∈ p.cues ↔ (k,a) ∈ q.cues := (Plan.label_eq.mp (h.label pos le)).2.2.2.2.1 a

theorem event (pos : n ≠ 0) {u : ℤ} (le : u ≤ (n:ℤ)+Plan.horizon) (a : Packet) :
    p.On (.event a) u ↔ q.On (.event a) u := by
  constructor
  · rintro ⟨t,rfl,hit⟩
    exact ⟨t,rfl,(h.cues pos (by omega) a).mp hit⟩
  · rintro ⟨t,rfl,hit⟩
    exact ⟨t,rfl,(h.cues pos (by omega) a).mpr hit⟩

theorem debit (high : 180*beat ≤ target) (i : ℤ) {t : ℤ} (cut : t ≤ (n:ℤ)+1) :
    p.debit i t = q.debit i t := by
  have gap := Pace.order
  have lead := Pace.margins
  by_cases zero : n = 0
  · have early : Pace.H ≤ p.extent := Int.ofNat_le.mpr (p.floor high)
    have next : Pace.H ≤ q.extent := Int.ofNat_le.mpr (q.floor high)
    rw [Plan.debit,Plan.debit,lamp.iff]
    omega
  · rcases h.suffix zero with rfl|⟨new,old⟩
    · rfl
    · unfold Plan.LiveAt at new old
      rw [Plan.debit,Plan.debit,lamp.iff]
      omega

end Grid.Retains

end

end Planar.Relay
