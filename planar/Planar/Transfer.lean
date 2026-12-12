import Planar.Drain

/-! # The six changes of coordinates inside a command -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable (board : Board) (v b : Int)

theorem split_action :
    SameLine ((Key.split.fire board).act (crest (.q 8) ink v b))
      ((enterLane .r).act (ray G v (b+v))) := by
  refine Pipe.follow (crest_cut (r := ink) (U := v) (by rw [Key.tag])) ?_
  have move := Pipe.port_act (c := ink) (q := 0) (s := G) (h := 1)
    (by decide) (by decide) v b
  rw [one_mul] at move
  exact Pipe.follow move (.refl _)

theorem arm_action :
    SameLine ((Key.arm.fire board).act (crest .c ink v b))
      ((enterLane (.q 0)).act (ray ink (v-b) v)) := by
  refine Pipe.follow (crest_cut (r := ink) (U := v-b) (by
    rw [Key.tag,show c.tag=0 by decide]; ring)) ?_
  have move := Pipe.port_act (c := ink) (q := 0) (s := ink) (h := 1)
    (by decide) (by decide) (v-b) b
  rw [one_mul,add_sub_cancel] at move
  exact Pipe.follow move (.refl _)

theorem mirror_action :
    SameLine ((Key.mirror.fire board).act (crest (.q 0) ink v b))
      ((enterLane .c).act (ray H (-(v-b)) (b-Z*(v-b)))) := by
  refine Pipe.follow (crest_cut (r := ink) (U := v-b) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := ink) (q := 0) (s := -H) (h := -Z)
    (by decide) (by decide) (v-b) b
  rw [neg_mul,← sub_eq_add_neg] at move
  refine Pipe.follow move ((enterLane .c).congruent ?_)
  rw [wire,ray,wire,neg_mul,mul_neg]
  exact .refl _

theorem pair_action :
    SameLine ((Key.pair.fire board).act (crest (.q 1) ink v b))
      ((Key.pay board false).act (ray 1 (-(v+b)) (b-(v+b)))) := by
  refine Pipe.follow (crest_cut (r := -ink) (U := -(v+b)) (by rw [Key.tag]; ring)) ?_
  have move := Pipe.port_act (c := -ink) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) (-(v+b)) b
  rw [one_mul,← sub_eq_add_neg] at move
  exact Pipe.follow move (.refl _)

theorem triple_action :
    SameLine ((Key.triple.fire board).act (crest .c H v b))
      ((Key.pay board true).act (ray 1 (v-b) v)) := by
  refine Pipe.follow (crest_cut (r := H) (U := v-b) (by
    rw [Key.tag,show c.tag=0 by decide]; ring)) ?_
  have move := Pipe.port_act (c := H) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) (v-b) b
  rw [one_mul,add_sub_cancel] at move
  exact Pipe.follow move (.refl _)

theorem Pipe.divide (k : Nat) (s a b : Int) :
    SameLine ((drain (7*k)).act (ray s a b)) (ray s a (Z^k*b)) := by
  have approach : SameLine (ray s a b) (ray s (Z^k*a) (Z^k*b)) := by
    rw [ray,wire,ray,wire]
    exact (scaled (pow_ne_zero k (by decide : Z≠0)) (by ring) (by ring)).symm
  exact ((drain (7*k)).congruent approach).trans (drain_ray k s a _)

theorem test_action {u : Int} (eq : v+b=Z*u) :
    SameLine ((Key.test.fire board).act (crest .r G v b))
      ((enterLane .c).act (ray ink (v+b) (b-(v+b)-u))) := by
  refine Pipe.follow (crest_cut (r := G) (U := v+b) (by rw [Key.tag]; ring)) ?_
  rw [eq]
  have drain : SameLine ((Pipe.drain 7).act (ray G (Z*u) b)) (ray G u b) := by
    simpa only [pow_one] using Pipe.drain_ray 1 G u b
  have port := Pipe.port_act (c := G) (q := 0) (s := ink) (h := -(Z+1))
    (by decide) (by decide) u b
  refine Pipe.follow drain (Pipe.follow port ((Pipe.divide 3 _ _ _).trans ?_))
  have finish := Pipe.follow (Pipe.divide 4 ink (Z*u) (b-Z*u-u))
    (SameLine.refl ((Pipe.offset c).act _))
  refine SameLine.trans ?_ finish.symm
  rw [Pipe.offset,ray,wire,ray,wire,Pipe.change_act,show c.base=0 by decide]
  exact (scaled (by decide : Z≠0) (by ring) (by ring)).symm

end Planar.Sieve
