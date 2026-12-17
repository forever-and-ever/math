import Planar.RelayClearance

/-!
# One physical mask for all the switches

After the leading guard the fast part consists of four finite
families of signed units. The first two cross taps for a pair
cancel one ordinary contribution at each partner. The auxiliary
tap of a programmed output cancels at the mate of its primary.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- Each occurrence in a private input list has its own tap. -/
abbrev Feed (g : Scale) (target : ℕ) :=
  (f : Trial.Field g target) × Fin f.val.1.inputs.length

/-- Challenge, cross, programmed and private taps, in that order. -/
abbrev Jet (g : Scale) (target : ℕ) :=
  Bool ⊕ (Bool × Slot g target) ⊕ (Tap × Bool) ⊕ Feed g target

variable {g : Scale} {target : ℕ}

/-- The private wire occupying this index. -/
def Feed.input (p : Feed g target) := p.1.val.1.inputs.get p.2

theorem Feed.mem (p : Feed g target) : p.input ∈ p.1.val.1.inputs :=
  List.get_mem ..

theorem Feed.fits (p : Feed g target) : p.input.Fits := Trial.inputs_fit p.mem

namespace Jet

/-- The primary pushes a signed unit and the auxiliary reverses it. -/
def sign : Jet g target → ℤ
  | .inl _ => 1
  | .inr (.inl (_,s)) => if s.2 then 1 else -1
  | .inr (.inr (.inl (x,b))) => Tap.sign b * (Tap.aim g target x).sign
  | .inr (.inr (.inr f)) => f.input.sign

theorem unit (j : Jet g target) : sign j = 1 ∨ sign j = -1 := by
  rcases j with _ | (⟨_,s⟩ | (⟨x,b⟩|f))
  · exact .inl rfl
  · rw [sign]; split <;> simp
  · have one := (Tap.ready g target x).1
    cases b <;> simp [sign,Tap.sign] <;> omega
  · exact f.fits.1

end Jet

namespace Angles

variable (c : Angles g target)

/-- Fast challenge part of the mask. -/
def prompt (b : Bool) := c.query b-c.site none

/-- One tap for each side of a pair. -/
def slant (b : Bool) (s : Slot g target) :=
  (if s.2 then Pace.H*c.width else 0)+c.prompt b+c.site (some (mate s))-c.site (some s)

/-- Delay of the primary signed correction or impulse. -/
def directed (x : Tap) :=
  let a := Tap.aim g target x
  c.time a.delay (c.stripe a.rail+a.column*c.offset-c.site (some (barrel x)))

/-- Difference between the primary's mate and the auxiliary source. -/
def bend (x : Tap) := c.site (some (mate (barrel x)))-c.site (some (brace x))

/-- Delivery at a private test. -/
def spur (f : Trial.Field g target) (s : Spur g target) :=
  c.time s.delay (c.privateAt f+s.column*c.offset-c.site s.site)

/-- All fast delays beyond the compulsory leading ones. -/
def tap : Jet g target → ℤ
  | .inl b => c.prompt b
  | .inr (.inl (b,s)) => c.slant b s
  | .inr (.inr (.inl (x,b))) => c.directed x + if b then c.bend x else 0
  | .inr (.inr (.inr f)) => c.spur f.1 f.input

/-- The late taps have many cells to spare on both sides. -/
theorem delayed {d z : ℤ} (lo : Pace.early ≤ d) (hi : d ≤ Pace.late)
    (small : -c.width < z ∧ z < c.width) :
    1 ≤ c.time d z ∧ c.time d z < c.lag := by
  have rate := Pace.order
  have gap := c.pins
  have sz := c.size
  have pos := c.width_pos
  have width : c.width = 1000000*c.unit := rfl
  have before := mul_le_mul_of_nonneg_right (show 100 ≤ d by omega) pos.le
  have after := mul_le_mul_of_nonneg_right (show d+100 ≤ Pace.H by omega) pos.le
  rw [add_mul] at after
  rw [time,lag]
  omega

theorem slant_bounds (b : Bool) (s : Slot g target) :
    1 ≤ c.slant b s ∧ c.slant b s < c.lag := by
  have price := c.challenge b
  have k := c.pins
  have sz := c.size
  have lead := mul_le_mul_of_nonneg_right Pace.high.le c.width_pos.le
  have width : c.width = 1000000*c.unit := rfl
  obtain ⟨w,side⟩ := s
  have far := c.late w
  have near := c.early w
  cases side <;> simp only [slant,mate,prompt,lag,if_true,if_false,Bool.false_eq_true,
    Bool.not_false,Bool.not_true] <;> omega

theorem directed_bounds (x : Tap) (b : Bool) :
    1 ≤ c.directed x + (if b then c.bend x else 0) ∧
    c.directed x + (if b then c.bend x else 0) < c.lag := by
  let v := Tap.aim g target x
  obtain ⟨_,lo,hi,delay,timing⟩ := Tap.ready g target x
  have angle := c.column (i := v.column) (by unfold v; omega)
  have rails := c.rails v.rail
  have first : 50000*c.unit < c.site (some (barrel x)) ∧
      c.site (some (barrel x)) ≤ 50001*c.unit := c.early _
  have shift : -c.unit ≤ (if b then c.bend x else 0) ∧
      (if b then c.bend x else 0) ≤ c.unit := by
    have mateAt := c.late (.send x false)
    have back := c.late (.send x true)
    cases b <;> simp only [bend,mate,barrel,brace,Bool.not_false,if_true,if_false,
      Bool.false_eq_true] <;> omega
  let z := c.stripe v.rail+v.column*c.offset-c.site (some (barrel x)) +
    (if b then c.bend x else 0)
  have sz := c.size
  have eq : c.directed x + (if b then c.bend x else 0) = c.time v.delay z := by
    unfold directed time z v
    rw [add_assoc]
  rw [eq]
  rcases timing with wait | ⟨zero,side,hit⟩
  · exact c.delayed wait delay (by unfold z width; omega)
  · have low : v.delay = 0 := zero
    have dest : v.rail = .challenge side := hit
    have clean := c.challenge side
    have k := c.pins
    have big := mul_le_mul_of_nonneg_right Pace.high.le c.width_pos.le
    have width : c.width = 1000000*c.unit := rfl
    rw [time,low,zero_mul,zero_add,lag]
    unfold z
    rw [dest]
    unfold query at clean
    omega

theorem spur_bounds (f : Trial.Field g target) {s : Spur g target} (h : s.Fits) :
    1 ≤ c.spur f s ∧ c.spur f s < c.lag := by
  obtain ⟨_,lo,hi,left,right⟩ := h
  have col := c.column (i := s.column) (by omega)
  have pos := mul_nonneg left c.width_pos.le
  have cap := mul_le_mul_of_nonneg_right (show s.delay+100 ≤ Pace.H by
    have := Pace.order; omega) c.width_pos.le
  rw [add_mul] at cap
  have site := c.sockets s.site
  have price := c.trial f
  have k := c.pins
  have sz := c.size
  have width : c.width = 1000000*c.unit := rfl
  rw [spur,time,lag]
  omega

theorem bounds (j : Jet g target) : 1 ≤ c.tap j ∧ c.tap j < c.lag := by
  rcases j with b | (⟨t,s⟩ | (⟨x,a⟩|f))
  · have price := c.challenge b
    have sz := c.size
    have k := c.pins
    have lead := mul_le_mul_of_nonneg_right Pace.high.le c.width_pos.le
    have width : c.width = 1000000*c.unit := rfl
    rw [tap,prompt,lag]
    omega
  · exact c.slant_bounds t s
  · exact c.directed_bounds x a
  · exact c.spur_bounds f.1 f.fits

end Angles
end

end Planar.Relay
