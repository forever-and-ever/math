import Planar.RelayTranscribe

/-!
# Changing plans in mid-tick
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

open Beam

namespace Standing

variable {p q : Plan g target} {n i k : ℕ} {s : Cursor} (ok : Standing p i s n)
include ok

theorem preserved (high : 180*beat ≤ target) (keep : Grid.Retains p q k)
    (pos : 0 < k) (lo : 2*i ≤ k) (hi : k ≤ 2*i+1) (m : Rig) :
    Standing q i s n ∧ p.credit m i = q.credit m i := by
  have style := keep.style pos.ne'
  have next := keep.enough high (hi.trans_lt ok.room)
  cases ok with
  | @line r v _ _ _ le seat =>
    cases q with
    | launch | finish => simp [Plan.style] at style
    | line f w =>
      have bound : i ≤ f.last := by rw [Plan.extent,instant] at next; omega
      exact ⟨.line bound (keep.cursor pos lo le bound seat),keep.credit pos lo le bound m⟩
  | terminal lt =>
    cases q with
    | launch | line => simp [Plan.style] at style
    | finish => exact ⟨.terminal lt,rfl⟩
  | mistaken early =>
    cases q with
    | finish | line => simp [Plan.style] at style
    | launch => exact ⟨.mistaken early,rfl⟩

theorem renew (high : 180*beat ≤ target) (keep : Grid.Retains p q k)
    (lo : 2*i ≤ k) (hi : k ≤ 2*i+1) (m : Rig) (d : ℤ) :
    Standing q i s n ∧ p.tried m i d = q.tried m i d := by
  rcases Nat.eq_zero_or_pos k with zero|pos
  · have eq : i = 0 := by omega
    subst i
    exact ⟨by cases ok with
      | @line r v _ _ _ _ here =>
        have age : n = 0 := by
          have h := here.2.symm.trans v.start.2
          simp only [stamp,Prod.mk.injEq,Fin.mk.injEq] at h
          omega
        rw [here.1.symm.trans v.start.1,age]
        exact Standing.start high q
      | terminal | mistaken => exact Standing.start high q,
      by rw [Plan.tried_zero,Plan.tried_zero]⟩
  · obtain ⟨seat,eq⟩ := ok.preserved high keep pos lo hi m
    exact ⟨seat,by rw [Plan.tried,Plan.tried,eq]⟩

end Standing

end

end Planar.Relay
