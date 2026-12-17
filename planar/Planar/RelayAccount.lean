import Planar.RelayWave

/-!
# Two copies of each packet correction
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

theorem tracks {M : Type} [AddCommMonoid M] (f : Packet.Track → M) :
    ∑ s, f s = f .signal + (f .before + f .after) := by
  have all : (Finset.univ : Finset Packet.Track) = {.signal,.before,.after} := by
    ext s
    cases s <;> simp
  rw [all,Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton]

namespace Plan

variable (p : Plan g target)

/-- Sum over packet rows first, so the same formula works for all
three Laurent polynomials. -/
theorem account (high : 180*beat ≤ target) (u : Stripe) (i t : ℤ) :
    p.grid.tax u i t =
      ∑ s : Packet.Track, ∑ b, if rail s b = u then p.earn s i t else 0 := by
  simp only [Grid.tax,Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fintype.sum_prod_type]
  have parcel (a : Packet) :
      (∑ f : Fragment a s, ∑ b,
        let v : Tap := .inl ⟨a,s,f,b⟩
        p.grid.unit v u (some (barrel v)) i t) =
      ∑ b, if rail s b = u then wave s a i *
        lamp (p.On (.event a) (t+Pace.jump s-i*Pace.J)) else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => p.bundle high u a s b i t
  calc
    _ = ∑ a : Packet, ∑ b, if rail s b = u then wave s a i *
          lamp (p.On (.event a) (t+Pace.jump s-i*Pace.J)) else 0 :=
      Finset.sum_congr rfl fun a _ => parcel a
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,
      earn,scatter]

theorem tax_signal (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    p.grid.tax (.signal b) i t = p.earn .signal i t := by
  cases b <;> simp [p.account high,tracks,rail]

theorem tax_challenge (high : 180*beat ≤ target) (b : Bool) (i t : ℤ) :
    p.grid.tax (.challenge b) i t = p.earn .before i t + p.earn .after i t := by
  cases b <;> simp [p.account high,tracks,rail]

end Plan

end

end Planar.Relay
