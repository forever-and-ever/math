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

/-- A single guess must delete this many zeros. -/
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
def Q := P^g.u.width

/-- Logical base. -/
def Z := P^g.size

/-- Denominator of the periodic background. -/
def D := 1-g.Z

/-- Unit part of the signal scale. -/
def U := 1+g.Q

/-- Two copies of the signal. -/
def gain := P^g.focus*g.U

/-- Contribution from a state at location k. -/
def mark (k : Nat) := P^g.origin*P^k

/-- Background after the initial guard. -/
def floor := g.Q*(g.u.val (fun r => -spot r)+g.Q*(g.u.val g.backing+
    g.Q*(g.u.val g.backing+P^g.u.span+g.Q)))

/-- Constant term of one block. -/
def ground := P^g.hall*(1+P*g.floor)

/-- The three masks (the last used twice). -/
def paint := g.u.val g.wall+g.Q*(g.u.val g.key-g.Q*(1+g.Q)*g.u.val g.note)

/-- Translation applied immediately after the guess deletes its zeros. -/
def ink := P^g.u.span*P*(g.paint+g.Z*P^g.u.span)

/-- Raw body with the guard at each end. -/
def body (i : V) (d t : Int) (k : Nat) := 1 :: g.fields i d t k

theorem body_length (i : V) (d t : Int) (k : Nat) :
    g.hall+(g.body i d t k).length=g.size := by rw [body,List.length_cons,length,size]; omega

theorem width_pos : 0 < g.u.width := Nat.succ_pos _

theorem bounds : g.u.span < g.reach ∧ 0 < g.reach ∧ g.origin+g.u.span < g.focus ∧
    g.focus < g.size := by
  unfold focus size origin hall reach Ruler.width
  omega

theorem clear : ¬P ∣ g.D := power_unit _ (by have := g.bounds; omega)

theorem unscaled : ¬P ∣ g.U := by
  have hit : P ∣ g.Q := dvd_pow_self _ g.width_pos.ne'
  exact fun bad => (by decide : ¬ P ∣ 1) ((dvd_add_left hit).mp bad)

private theorem value (i : V) (d t : Int) {k : Nat} (small : k≤g.u.span) :
    digits (g.fields i d t k) =
      g.floor + P^(g.u.loc i)*P^g.u.span + g.Q^2*P^g.u.span*g.U*d + t*P^k*g.paint := by
  have put := g.u.translate g.wall g.wall_support small
  have force := g.u.translate g.key g.key_support small
  have sign := g.u.translate g.note g.note_support small
  simp only [fields,links,lock,test,digits_append,Ruler.row_length]
  change g.u.val _ + P^g.u.width*(g.u.val _ + P^g.u.width*(g.u.val _ + P^g.u.width*
    (g.u.val _ + P^g.u.width*digits [1]))) = _
  simp only [Ruler.sum,g.memory_val,put,force,sign,Ruler.center,digits,floor,paint,U,Q]
  ring

theorem etch (i : V) (d t : Int) {k : Nat} (small : k≤g.u.span) :
    P^g.hall*digits (g.body i d t k) + g.Z*(t*g.mark k) =
    g.ground + g.mark (g.u.loc i) + g.gain*d + P^g.reach*t*P^k*g.ink := by
  rw [body,digits,g.value i d t small]
  simp only [mark,ground,gain,ink,focus,origin,hall,pow_add,pow_one,
    show P^(2*g.u.width)=g.Q^2 by rw [Nat.mul_comm,pow_mul,Q]]
  ring

end
end Planar.Prism.Graph
