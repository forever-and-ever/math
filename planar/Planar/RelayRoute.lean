import Planar.RelayTaps

/-!
# Landing positions of all fast taps
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

namespace Jet

/-- The displaced challenge offset, including the pin case. -/
def loft : Site g target → Drift g target
  | none => .main
  | some s => .high s

/-- The cross tap aimed at a slot meets its mate's challenge. -/
def hook (s : Slot g target) (z : Site g target) : Drift g target :=
  if h : z = some s then .high (mate s) else .cross s z h

/-- The unwanted primary response on the mate and the compensating
response on the brace have exactly this phase. -/
def knot (x : Tap) : Drift g target := .cross (barrel x) none (by simp)

/-- Action of one primary tap on an arbitrary site. -/
def direct (x : Tap) (z : Site g target) : Drift g target :=
  if h : z = some (barrel x) then .main
  else if w : z = some (mate (barrel x)) then knot x else .shot x z h w

/-- Action of the corresponding compensating tap. -/
def back (x : Tap) (z : Site g target) : Drift g target :=
  if h : z = some (brace x) then knot x else .recoil x z h

/-- Action of a private tap on any site. -/
def aimAt (s z : Site g target) : Skew g target :=
  if h : z = s then .plain else .miss s z h

/-- The family hit by a tap firing on a particular site. -/
def dest (j : Jet g target) (z : Site g target) : Aisle g target :=
  match j with
  | .inl b => .track (.challenge b) (loft z)
  | .inr (.inl (b,s)) => .track (.challenge b) (hook s z)
  | .inr (.inr (.inl (x,b))) =>
    .track (Tap.aim g target x).rail (if b then back x z else direct x z)
  | .inr (.inr (.inr f)) => .test f.1 (aimAt f.input.site z)

/-- Column displacement of a tap relative to the source. -/
def column : Jet g target → ℤ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (x,_))) => (Tap.aim g target x).column
  | .inr (.inr (.inr f)) => f.input.column

/-- Whole frames of displacement before correcting for offsets. -/
def delay : Jet g target → ℤ
  | .inl _ => 0
  | .inr (.inl (_,s)) => if s.2 then Pace.H else 0
  | .inr (.inr (.inl (x,_))) => (Tap.aim g target x).delay
  | .inr (.inr (.inr f)) => f.input.delay

theorem margins (j : Jet g target) :
    -64 ≤ column j ∧ column j ≤ 97 ∧ 0 ≤ delay j ∧ delay j ≤ Pace.H := by
  have ord := Pace.order
  rcases j with _ | (⟨_,s⟩ | (⟨x,b⟩|f))
  · rw [column,delay]; omega
  · rw [column,delay]; split <;> omega
  · have m := (Tap.ready g target x).2
    rw [column,delay]
    omega
  · have m := f.fits.2
    rw [column,delay]
    omega

end Jet

namespace Angles
open Jet

variable (c : Angles g target)

private theorem slant_eq (s : Slot g target) (z : Site g target) (b : Bool) (i : ℤ) :
    c.place (.track (.challenge b) (hook s z)) i =
    c.prompt b + c.site (some (mate s))-c.site (some s)+c.site z + i*c.offset := by
  rw [hook,prompt,query]
  split
  · next h => rw [high,h]; abel
  · rw [cross]; abel

private theorem direct_eq (x : Tap) (z : Site g target) (u : Stripe) (i : ℤ) :
    c.place (.track u (direct x z)) i =
      c.stripe u - c.site (some (barrel x)) + c.site z + i*c.offset := by
  rw [direct]
  split
  · next h => rw [main,h]; abel
  · split
    · next w => rw [knot,cross,w]; abel
    · rw [shot]; abel

private theorem back_eq (x : Tap) (z : Site g target) (u : Stripe) (i : ℤ) :
    c.place (.track u (back x z)) i =
      c.stripe u - c.site (some (barrel x)) + c.bend x + c.site z + i*c.offset := by
  rw [back,bend]
  split
  · next h => rw [knot,cross,h]; abel
  · rw [recoil]; abel

/-- Exact, unreduced cell coordinate of a delivery, including
all off-target activations of every tap. -/
theorem landing (j : Jet g target) (z : Site g target) (i t : ℤ) :
    c.time t (c.place (.button z) i) + c.tap j =
      c.time (t+delay j) (c.place (dest j z) (i+Jet.column j)) := by
  rw [button,time,time,add_mul]
  rcases j with b | (⟨b,s⟩ | (⟨x,b⟩|f))
  · cases z <;> simp only [tap,prompt,query,dest,delay,Jet.column,loft,main,high] <;> ring
  · rw [tap,slant,dest,slant_eq,Jet.column,delay]
    cases s.2 <;> simp <;> ring
  · rw [tap,directed,dest,delay,Jet.column]
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,time,back_eq,direct_eq] <;> ring
  · rw [tap,spur,dest,aimAt,delay,Jet.column,time]
    split
    · next h => rw [plain,h]; ring
    · rw [miss]; ring

end Angles

end

end Planar.Relay
