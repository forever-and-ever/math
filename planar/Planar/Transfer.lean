import Planar.Tone

/-! # The split, two turns and exit -/

namespace Planar.Sieve
open Mortality Compiler Tape

variable (board : Board) (v b : Int)

private theorem drain_add (n k : Nat) (u : Vec2) :
    (Pipe.drain (n+k)).act u=(Pipe.drain k).act ((Pipe.drain n).act u) := by
  induction n generalizing u with
  | zero => rw [Nat.zero_add,Pipe.drain_zero]
  | succ n ih =>
    rw [Nat.succ_add,Pipe.drain,Pipe.chain_act,ih]
    exact congrArg (Pipe.drain k).act (Pipe.chain_act _ _ _).symm

private theorem signed (s x y : Int) : ray (-s) x y=ray s (-x) y := by
  rw [ray,ray,neg_mul,mul_neg]

theorem split_action :
    SameLine ((Key.split.fire board).act (crest ⟨true,1⟩ v b))
      ((enterLane ⟨false,0⟩).act (ray gain (Z*v) (b+Z*v))) := by
  refine Pipe.follow (crest_cut (U := v) (by rw [Key.tag])) ?_
  refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
  have take := Pipe.drain_ray 1 gain v (b+Z*v)
  rw [pow_one] at take
  rw [enterLane,Pipe.chain_act,Pipe.chain_act,show 44=11+33 by rfl,drain_add]
  exact (Pipe.offset ⟨false,4⟩).congruent ((Pipe.drain 33).congruent take.symm)

theorem flip_action :
    SameLine ((Key.flip.fire board).act (crest ⟨false,0⟩ v b))
      ((enterLane ⟨true,0⟩).act (ray gain (-(v-b)) b)) := by
  refine Pipe.follow (crest_cut (U := v-b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := gain) (s := -gain) (h := 0)
    (by decide) (by decide) (v-b) b
  rw [zero_mul,add_zero,signed] at move
  exact Pipe.follow move (.refl _)

theorem pivot_action :
    SameLine ((Key.pivot.fire board).act (crest ⟨false,0⟩ v b))
      ((enterLane ⟨false,6⟩).act (ray gain (v+b) (-v))) := by
  refine Pipe.follow (crest_cut (U := v+b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := gain) (s := gain) (h := -1)
    (by decide) (by decide) (v+b) b
  rw [show b+ -1*(v+b)= -v by ring] at move
  exact Pipe.follow move (.refl _)

theorem exit_action :
    SameLine ((Key.exit.fire board).act (crest ⟨true,1⟩ v b))
      ((Key.pay board).act (ray 1 (-(v-b)) v)) := by
  refine Pipe.follow (crest_cut (U := v-b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := gain) (s := -1) (h := 1)
    (by decide) (by decide) (v-b) b
  rw [one_mul,add_sub_cancel,signed] at move
  exact Pipe.follow move (.refl _)

end Planar.Sieve
