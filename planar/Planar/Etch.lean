import Planar.Fields

/-!
# The block identity

A block is a long corridor of zeros, a 1, and the four fields with
their final guard. The static background repeats with denominator
1−Z. The guess paints the four fields and leaves one mark in the next
block. This is the sole source of state in the scanner.
-/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type} (g : Graph V)

/-- A write consumes this many zeros, including the forced run of ones. -/
def reach := 4*g.u.width+3

/-- Length of the whole corridor. -/
def hall := g.reach+g.u.span

/-- Position of the state mark before applying its shift. -/
def origin := g.hall+1+g.u.span

/-- First copy of the incoming logical digit. -/
def focus := g.origin+2*g.u.width

/-- Physical digits per logical digit. -/
def size := g.hall+1+(4*g.u.width+1)

/-- Physical radix of one field. -/
def Q := grain^g.u.width

/-- Logical base. -/
def Z := grain^g.size

/-- Denominator of the periodic background. -/
def D := 1-g.Z

/-- Unit part of the signal scale. -/
def U := 1+g.Q

/-- Two copies of the signal. -/
def gain := grain^g.focus*g.U

/-- Contribution from a state at location k. -/
def mark (k : Nat) := grain^g.origin*grain^k

/-- Background after the initial guard. -/
def floor := g.Q*(g.u.val (fun r => -spot r)+g.Q*(g.u.val g.backing+
    g.Q*(g.u.val g.backing+grain^g.u.span+g.Q)))

/-- Constant term of one block. -/
def ground := grain^g.hall*(1+grain*g.floor)

/-- The three masks (the last used twice). -/
def paint := g.u.val g.wall+g.Q*(g.u.val g.key-g.Q*(1+g.Q)*g.u.val g.note)

/-- Mask remaining when the forced ones have been read. -/
def ink := grain^g.u.span*grain*(g.paint+g.Z*grain^g.u.span)

/-- Raw body with the guard at each end. -/
def body (i : V) (d t : Int) (k : Nat) := 1 :: g.fields i d t k

theorem body_length (i : V) (d t : Int) (k : Nat) :
    g.hall+(g.body i d t k).length=g.size := by rw [body,List.length_cons,length,size]; omega

theorem width_pos : 0 < g.u.width := Nat.succ_pos _

theorem bounds : g.u.span < g.reach ∧ 0 < g.reach ∧ g.origin+g.u.span < g.focus ∧
    g.focus < g.size := by
  unfold focus size origin hall reach Ruler.width
  omega

theorem size_pos : 0<g.size := by have := g.bounds; omega

theorem clear : IsUnit g.D := grain_unit (dvd_pow_self _ g.size_pos.ne')

theorem unscaled : IsUnit g.U :=
  unit_add isUnit_one (grain_dvd.trans (dvd_pow_self _ g.width_pos.ne'))

theorem Z_low : pole ∣ g.Z := grain_dvd.trans (dvd_pow_self _ g.size_pos.ne')

theorem Z_pos : 0<g.Z := pow_pos grain_pos _

private theorem value (i : V) (d t : Int) {k : Nat} (small : k≤g.u.span) :
    digits (g.fields i d t k) =
      g.floor + grain^(g.u.loc i)*grain^g.u.span + g.Q^2*grain^g.u.span*g.U*d + (t:R)*grain^k*g.paint := by
  have put := g.u.translate g.wall g.wall_support small
  have force := g.u.translate g.key g.key_support small
  have sign := g.u.translate g.note g.note_support small
  simp only [fields,links,lock,test,digits_append,Ruler.row_length]
  change g.u.val _ + grain^g.u.width*(g.u.val _ + grain^g.u.width*(g.u.val _ + grain^g.u.width*
    (g.u.val _ + grain^g.u.width*digits [1]))) = _
  simp only [Ruler.sum,g.memory_val,put,force,sign,Ruler.center,digits,floor,paint,U,Q]
  push_cast
  ring

theorem etch (i : V) (d t : Int) {k : Nat} (small : k≤g.u.span) :
    grain^g.hall*digits (g.body i d t k) + g.Z*((t:R)*g.mark k) =
    g.ground + g.mark (g.u.loc i) + g.gain*(d:R) + grain^g.reach*t*grain^k*g.ink := by
  rw [body,digits,g.value i d t small]
  simp only [mark,ground,gain,ink,focus,origin,hall,pow_add,pow_one,
    show grain^(2*g.u.width)=g.Q^2 by rw [Nat.mul_comm,pow_mul,Q]]
  push_cast
  ring

end
end Planar.Prism.Graph
