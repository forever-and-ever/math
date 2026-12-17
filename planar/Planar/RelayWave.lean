import Planar.RelayLevy

/-!
# Coefficients of translated trains
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

theorem signedCopies (n x : ℤ) : (∑ _ : Fin n.natAbs, n.sign*x) = n*x := by
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_comm (n.natAbs:ℤ),Int.sign_mul_natAbs]

/-- The charge at one column of one packet after translation by
all its unit corrections. -/
def wave (s : Packet.Track) (a : Packet) (i : ℤ) :=
  ((a.correction s).map fun e => e.2 * sectionBit i e.1).sum

theorem fragments (s : Packet.Track) (a : Packet) (i : ℤ) :
    (∑ f : Fragment a s,
      let e := (a.correction s).get f.1
      e.2.sign * sectionBit i e.1) = wave s a i := by
  rw [Fintype.sum_sigma,wave,← sum_indexes]
  exact Finset.sum_congr rfl fun k _ =>
    signedCopies ((a.correction s).get k).2 (sectionBit i ((a.correction s).get k).1)

/-- Left and right copies on the same kind of rail. -/
def rail (s : Packet.Track) (b : Bool) :=
  if s = .signal then Stripe.signal b else Stripe.challenge b

namespace Plan

variable (p : Plan g target)

/-- Place packets according to their actual anchors. -/
def scatter (d : ℤ) (f : Packet → ℤ → ℤ) (i t : ℤ) :=
  ∑ a : Packet, f a i * lamp (p.On (.event a) (t+d-i*Pace.J))

/-- The contribution of one packet track to the tax. -/
def earn (s : Packet.Track) := p.scatter (Pace.jump s) (wave s)

theorem signed_train (high : 180*beat ≤ target) (u : Stripe) (a : Packet)
    (s : Packet.Track) (f : Fragment a s) (b : Bool) (i t : ℤ) :
    let v : Tap := .inl ⟨a,s,f,b⟩
    let e := (a.correction s).get f.1
    p.grid.unit v u (some (barrel v)) i t =
      if rail s b = u then (e.2.sign * sectionBit i e.1) *
        lamp (p.On (.event a) (t+Pace.jump s-i*Pace.J)) else 0 := by
  let v : Tap := .inl ⟨a,s,f,b⟩
  let e := (a.correction s).get f.1
  change (if rail s b = u then e.2.sign * lamp (p.train (.send v false)
      (i-e.1) (t-Pace.shift a)) else 0) = _
  have whenPaid := Tap.correction (p := p) (t := t-Pace.shift a-(i-e.1)*Pace.J) high a s f b
  have stamp : t-Pace.shift a-(i-e.1)*Pace.J+Pace.credit a s e.1 =
      t+Pace.jump s-i*Pace.J := by rw [Pace.credit]; ring
  have delivered : p.Sends (Wire.driver (.send v false)) (t-Pace.shift a-(i-e.1)*Pace.J) ↔
      p.On (.event a) (t+Pace.jump s-i*Pace.J) := by
    rw [← stamp]
    exact whenPaid
  rw [train,delivered,← and_assoc,lamp.select,← mul_assoc]
  rfl

theorem bundle (high : 180*beat ≤ target) (u : Stripe) (a : Packet)
    (s : Packet.Track) (b : Bool) (i t : ℤ) :
    (∑ f : Fragment a s,
       let v : Tap := .inl ⟨a,s,f,b⟩
       p.grid.unit v u (some (barrel v)) i t) =
      if rail s b = u then wave s a i *
        lamp (p.On (.event a) (t+Pace.jump s-i*Pace.J)) else 0 := by
  simp only [p.signed_train high,Finset.sum_ite_irrel,Finset.sum_const_zero,
    ← Finset.sum_mul,fragments]

end Plan

end

end Planar.Relay
