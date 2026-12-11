import Planar.ROM

/-! Eleven fixed matrices read and restore a cyclic residue table. -/

namespace Planar.ROM
open Mortality Mortality.Compiler FixedAllocation Tape Network
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- A residue filter with private scan and synchronization phases. -/
structure Gate where
  /-- Residue table. -/
  mask : Mask
  /-- Entry phase. -/
  src : Nat
  /-- Private read phase. -/
  test : Nat
  /-- Private synchronization phase. -/
  sync : Nat
  /-- Exit phase. -/
  dst : Nat
  /-- Fixed subtraction at exit. -/
  drop : Nat

/-- Instructions of the filter. -/
inductive Pass | enter | zero (c : Cat) | accept | sync (c : Cat) (marker : Bool) | leave
  deriving DecidableEq

/-- The eleven instructions; the delimiter with a marker is the exit. -/
def symbols : List Pass := [.enter,.zero .yes,.zero .no,.zero .last,.accept,
  .sync .yes false,.sync .no false,.sync .last false,.sync .yes true,.sync .no true,.leave]

theorem symbol_count : symbols.length=11 := rfl

/-- First physical letter of a filter instruction. -/
def Gate.hd (g : Gate) : Pass → PhysicalTemplate
  | .enter => letter g.src g.test (-P*g.mask.rom 1) 0 0
  | .zero c => letter g.test g.test (g.mask.read c 0) 0 0
  | .accept => letter g.test g.sync (-1+1) 0 0
  | .sync c b => letter g.sync g.sync (g.mask.read c (if b then 1 else 0)) 0 0
  | .leave => letter g.sync g.dst (g.mask.code .last+1) 0 0

/-- Physical word implementing a filter instruction and its fixed subtraction. -/
def Gate.word (g : Gate) (a : Pass) : Block := g.hd a ::
  (if a=.leave then List.replicate g.drop (letter g.dst g.dst 0 1 (-1)) else [])

/-- Reserved residue of the deletion digit. -/
def low : Pass → Int
  | .enter | .accept => 0 | .zero c => c.d | .sync c b => c.d+(if b then 1 else 0) | .leave => 4

theorem low_reserved (a : Pass) : ReservedDigit (low a) := by
  cases a with
  | enter | accept | leave => simp [low,ReservedDigit]
  | zero c => cases c <;> simp [low,Cat.d,ReservedDigit]
  | sync c b => cases c <;> cases b <;> simp [low,Cat.d,ReservedDigit]

/-- Source phase inferred from a surviving reader instruction. -/
def Gate.virtualSrc (g : Gate) : Pass → Nat
  | .enter => g.src | .accept => g.test
  | .zero c => g.test+g.mask.offset c
  | .sync c _ => g.sync+g.mask.offset c | .leave => g.sync+g.mask.offset .last

theorem gate_guard (g : Gate) (a : Pass) {v : Vec2} {r : Block}
    (safe : AllStatesLocal codingPrime ((g.hd a)::r) v) :
    InPhaseAt codingPrime (g.virtualSrc a) (low a) v := by
  cases a with
  | enter => exact normalized_guard (k := -g.mask.rom 1) (by simp [low]) (low_reserved .enter) safe.1 safe.2.start
  | zero c =>
    exact colored_guard (s := g.test) (t := g.test) (o := g.mask.offset c) (raw := g.mask.read c 0)
      (k := if c=.last then -g.mask.rom 0 else 0)
      (by cases c <;> simp [Mask.read,Mask.code,low] ;ring) (low_reserved (.zero c)) safe.1 safe.2.start
  | accept => exact start_tag (low_reserved .accept) safe
  | sync c b =>
    exact colored_guard (s := g.sync) (t := g.sync) (o := g.mask.offset c)
      (raw := g.mask.read c (if b then 1 else 0)) (k := if c=.last then -g.mask.rom 0 else 0)
      (by cases c <;> cases b <;> simp [Mask.read,Mask.code,low] <;> ring)
      (low_reserved (.sync c b)) safe.1 safe.2.start
  | leave =>
    exact colored_guard (s := g.sync) (t := g.dst) (o := g.mask.offset .last)
      (raw := g.mask.code .last+1) (k := 0) (by simp [Mask.code,low,Cat.d];ring)
      (low_reserved .leave) safe.1 safe.2.start

theorem enter_ok (g : Gate) (n : Nat) : SameLine (play (g.word .enter) (point g.src (n+1) (n+1)))
    (smear g.test (g.mask.rom 1) n (n+1)) := by
  simpa only [Gate.word,Gate.hd,reduceCtorEq,if_false,play,physicalWordAction,clear] using
    (read_zero (s := g.src) (t := g.test) (z := n) (n := n+1) (a := 0) (b := g.mask.rom 1)
      (d := -P*g.mask.rom 1) (by ring))

theorem zero_ok (g : Gate) {i : Nat} (hi : i<g.mask.span) (z n : Nat) :
    SameLine (play (g.word (.zero (g.mask.cat i))) (smear g.test (g.mask.rom i) (z+1) n))
      (smear g.test (g.mask.rom (g.mask.next i)) z n) := by
  apply read_zero
  simpa using advance g.mask hi 0

theorem accept_ok (g : Gate) {i : Nat} (hi : i<g.mask.span) (ok : g.mask.cat i=.yes) (n : Nat) :
    SameLine (play (g.word .accept) (smear g.test (g.mask.rom i) 0 n))
      (smear g.sync (g.mask.rom (g.mask.next i)) n n) := by
  apply read_marker
  simpa [ok,Mask.read,Mask.code,Mask.offset,Cat.d] using advance g.mask hi 1

theorem sync_zero (g : Gate) {i : Nat} (hi : i<g.mask.span) (z n : Nat) :
    SameLine (play (g.word (.sync (g.mask.cat i) false)) (smear g.sync (g.mask.rom i) (z+1) n))
      (smear g.sync (g.mask.rom (g.mask.next i)) z n) := by
  apply read_zero; simpa using advance g.mask hi 0

theorem sync_mark (g : Gate) {i : Nat} (hi : i<g.mask.span) (n : Nat) :
    SameLine (play (g.word (.sync (g.mask.cat i) true)) (smear g.sync (g.mask.rom i) 0 n))
      (smear g.sync (g.mask.rom (g.mask.next i)) n n) := by
  apply read_marker; exact advance g.mask hi 1

theorem last_rom (m : Mask) {i : Nat} (h : m.cat i=.last) : m.rom i=m.code .last := by
  by_cases eq : i+1=m.span
  · simp [Mask.rom,show m.span-i=1 by omega,suffix,h]
  · simp [Mask.cat,eq] at h; split at h <;> contradiction

theorem leave_head (g : Gate) {i : Nat} (h : g.mask.cat i=.last) (n : Nat) :
    SameLine ((g.hd .leave).act codingPrime (smear g.sync (g.mask.rom i) 0 n)) (point g.dst n n) := by
  rw [← clear g.dst n n]
  apply read_marker
  rw [last_rom g.mask h];ring

theorem cat_digit {a b : Cat} {u v : Bool}
    (h : a.d+(if u then 1 else 0) = b.d+(if v then 1 else 0)) : a=b ∧ u=v := by
  cases a <;> cases b <;> cases u <;> cases v <;> simp_all [Cat.d]

theorem next_lt (m : Mask) (i : Nat) : m.next i < m.span := Nat.mod_lt _ (by have := m.two_le;omega)

theorem cat_yes (m : Mask) {i : Nat} (h : m.cat i=.yes) : m.allowed i=true := by
  simp [Mask.cat] at h; split at h <;> simp_all

theorem cat_if (m : Mask) {i : Nat} (h : m.allowed i=true) (off : m.allowed (m.span-1)=false) : m.cat i=.yes := by
  have ne : i+1≠m.span := by intro eq; rw [show i=m.span-1 by omega, off] at h; contradiction
  simp [Mask.cat,ne,h]

end Planar.ROM
