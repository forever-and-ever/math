import Planar.Active

/-! # The two cycles realize the event law -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart Calendar

variable {t : Test} {n k f : Nat} {h : List Bool} {v b d : Int} {c : Chart}

/-- Phase at the end of the current block. -/
def position (c : Chart) := ((c.i.val : Int)+1)%7

theorem cycle_after (c : Chart) : cycleAt c.q (position c)=c.advance 1 :=
  congrArg (mk c.q) (Fin.ext (by dsimp [cycleAt,position,advance]; omega))

theorem pair_rule {x y : Bool} (nz : d≠0) (first : mark c.bit+d=mark x)
    (second : mark c.tail+d=mark y) : passes c.q (position c) d := by
  have rule : ∀ q : Bool, ∀ i : Fin 7, ∀ a b : Bool,
      let j := mk q i
      let u := mark a-mark j.bit
      u≠0 → mark j.tail+u=mark b → passes q (position j) u := by decide +kernel
  have hit := rule c.q c.i x y
  dsimp only at hit
  rw [show mark x-mark c.bit=d by omega] at hit
  exact hit nz second

private theorem regular {x : Bool} (sig : Tone v d) (den : Steady b)
    (nz : d≠0) (small : |d|<100) (eq : mark c.bit+d=mark x)
    (last : c.flag.bits <:+ h)
    (go : Hit t n (h++[x]) ((Pipe.cut (dye x)).act (crest c v b))) :
    onCycle Z (active t n) c.q (position c) k d v b := by
  obtain ⟨⟨y,tail⟩,next⟩ := second_bit den.unit (sig.relative den) small last eq go
  rw [← cycle_after] at next
  exact .inl ⟨pair_rule nz eq tail,_,_,by rw [Int.cast_sub,Int.cast_mul],rfl,den,next⟩

theorem cycle_pulse (sig : Tone v d) (den : Steady b) (nz : d≠0) (small : |d|<100)
    (last : c.flag.bits <:+ h) (go : Hit t n h (crest c v b)) :
    onCycle Z (active t n) c.q (position c) k d v b := by
  obtain ⟨no,fork,arm,bend,veer,exit⟩ := c.locks
  have turn := go.reading last (crest_head c den.unit (sig.relative den) small)
  generalize hf : c.flag=u at turn
  cases turn with
  | bit bit eq run => exact regular sig den nz small eq last run
  | endMark => contradiction
  | split eq =>
    obtain rfl := fork hf
    change 0+d=0 at eq
    omega
  | arm eq fire =>
    obtain rfl := arm hf
    change 1+d=0 at eq
    obtain rfl : d= -1 := by omega
    refine .inr (.inl ⟨rfl,rfl,by decide,v+b,-v,?_,?_,sig.sign,
      fire.transfer (arm_action _ _ _)⟩) <;> simp
  | bend eq fire =>
    obtain rfl := bend hf
    change 0+d=1 at eq
    obtain rfl : d=1 := by omega
    refine .inr (.inr (.inl ⟨rfl,rfl,by decide,-(v-b),v,?_,rfl,sig,
      fire.transfer (bend_action _ _ _)⟩))
    simp
  | exit eq fire =>
    obtain rfl := exit hf
    change 0+d=1 at eq
    obtain rfl : d=1 := by omega
    refine .inr (.inr (.inr (.inl ⟨rfl,rfl,by decide,-(v-b),v,?_,rfl,sig,
      fire.transfer (exit_action _ _ _)⟩)))
    simp
  | veer eq fire =>
    obtain rfl := veer hf
    change 0+d=1 at eq
    obtain rfl : d=1 := by omega
    refine .inr (.inr (.inr (.inr (.inl ⟨rfl,rfl,by decide,v-b,v,?_,rfl,sig,
      fire.transfer (veer_action _ _ _)⟩))))
    simp

theorem on_cycle {q : Bool} {p : Int} (pk : 0<k) (sig : Tone v d) (den : Steady b)
    (nz : d≠0) (small : |d|<100) (run : Arrive t n (cycleAt q p) v b k) :
    onCycle Z (active t n) q ((p+k)%7) k d v b := by
  rcases run with ⟨l,last,hit⟩|⟨f,lt,pos,slot,go⟩
  · have eq : (p+k)%7=position ((cycleAt q p).advance (k-1)) := by
      dsimp [cycleAt,advance,position]; omega
    rw [eq]
    exact cycle_pulse sig den nz small last hit
  · have seq := congrArg (fun c => c.i.val) slot
    have right : q=true := congrArg Chart.q slot
    dsimp [cycleAt,advance] at seq
    have base := den.from_height v pos
    have step : Entered t n ⟨false,0⟩ (Z^f*v) (b+Z^f*v) := go.transfer (split_action _ _ _)
    have high := (step.unwind base.unit (sig.from_unit (small_unit nz small))).1
    refine .inr (.inr (.inr (.inr (.inr ⟨right,f,by omega,by omega,by omega,
      _,_,?_,?_,base,step⟩))))
    · rw [zpow_natCast,Int.cast_mul,Int.cast_pow Z f]
    · rw [zpow_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow Z f]

end Planar.Sieve
