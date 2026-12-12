import Planar.Tone

/-! # The five changes of coordinates inside a command -/

namespace Planar.Sieve
open Mortality Compiler Tape

variable (board : Board) (v b : Int)

theorem split_action :
    SameLine ((Key.split.fire board).act (crest ⟨true,3⟩ v b))
      ((enterLane ⟨false,0⟩).act (ray gain v (b+v))) := by
  refine Pipe.follow (crest_cut (U := v) (by rw [Key.tag])) ?_
  have move := Pipe.port_act (c := gain) (s := gain) (h := 1)
    (by decide) (by decide) v b
  rw [one_mul] at move
  exact Pipe.follow move (.refl _)

theorem arm_action :
    SameLine ((Key.arm.fire board).act (crest ⟨false,2⟩ v b))
      ((enterLane ⟨true,0⟩).act (ray gain (v+b) (-v))) := by
  refine Pipe.follow (crest_cut (U := v+b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := gain) (s := gain) (h := -1)
    (by decide) (by decide) (v+b) b
  rw [show b+ -1*(v+b)= -v by ring] at move
  exact Pipe.follow move (.refl _)

private theorem negative (s : Int) (safe : ¬P ∣ -s) :
    SameLine ((Pipe.port gain (-s) 1 (by decide) safe).act (ray gain (v-b) b))
      (ray s (-(v-b)) v) := by
  have move := Pipe.port_act (c := gain) (s := -s) (h := 1)
    (by decide) safe (v-b) b
  rw [one_mul,add_sub_cancel] at move
  refine move.trans ?_
  rw [ray,ray,neg_mul,mul_neg]
  exact .refl _

theorem bend_action :
    SameLine ((Key.bend.fire board).act (crest ⟨false,3⟩ v b))
      ((enterLane ⟨false,3⟩).act (ray gain (-(v-b)) v)) := by
  refine Pipe.follow (crest_cut (U := v-b) (by rw [Key.tag]; ring)) ?_
  exact Pipe.follow (negative v b gain (by decide)) (.refl _)

theorem veer_action :
    SameLine ((Key.veer.fire board).act (crest ⟨true,4⟩ v b))
      ((enterLane ⟨true,3⟩).act (ray gain (v-b) v)) := by
  refine Pipe.follow (crest_cut (U := v-b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := gain) (s := gain) (h := 1)
    (by decide) (by decide) (v-b) b
  rw [one_mul,add_sub_cancel] at move
  exact Pipe.follow move (.refl _)

theorem exit_action :
    SameLine ((Key.exit.fire board).act (crest ⟨false,4⟩ v b))
      ((Key.pay board).act (ray 1 (-(v-b)) v)) := by
  refine Pipe.follow (crest_cut (U := v-b) (by rw [Key.tag]; ring)) ?_
  exact Pipe.follow (negative v b 1 (by decide)) (.refl _)

end Planar.Sieve
