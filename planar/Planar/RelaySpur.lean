import Planar.RelayShifted

/-!
# Signed taps for every private test

A tap aimed at a slot with one column offset also acts on every
other column of that slot. The response here includes all these
shifted copies. Its action at other slots will be separated by phase.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

/-- An entry in the tap list of a private check. -/
structure Spur (g : Scale) (target : ℕ) where
  /-- Intended source, with all pins at one site. -/
  site : Site g target
  /-- Polarity of the unit addition. -/
  sign : ℤ
  /-- Destination column relative to the source. -/
  column : ℤ
  /-- Whole frames before delivery. -/
  delay : ℤ

variable {g : Scale} {target : ℕ}

namespace Spur

/-- One input from each edge in a subset. -/
def row (f : Driver g target) (b : Bool) (x d : ℤ) : List (Spur g target) :=
  (Finset.univ.filter fun e => e ∈ f).toList.map fun e => ⟨some (.edge e,b),x,0,d⟩

/-- Paired wires for a private impulse. -/
def pair (r : Trigger) (x : ℤ) : List (Spur g target) :=
  [⟨some (probe r false),x,r.column false,r.delay⟩,
   ⟨some (probe r true),-x,r.column true,r.delay⟩]

/-- Signed unit term at one column of its intended destination. -/
def term (x : Grid g target) (i t : ℤ) (s : Spur g target) :=
  s.sign*x s.site (i-s.column) (t-s.delay)

/-- Sum at that position, excluding other sources. -/
def load (l : List (Spur g target)) (x : Grid g target) (i t : ℤ) :=
  (l.map (term x i t)).sum

theorem join (l m : List (Spur g target)) (x : Grid g target) (i t : ℤ) :
    load (l++m) x i t = load l x i t + load m x i t := by
  rw [load,load,load,List.map_append,List.sum_append]

theorem pair_eq (r : Trigger) (a : ℤ) (x : Grid g target) (i t : ℤ) :
    load (pair r a) x i t = a*x.impulse r i t := by
  simp only [load,pair,term,Grid.impulse,Grid.half,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,mul_add,mul_neg,neg_mul,sub_eq_add_neg]

theorem row_eq (f : Driver g target) (b : Bool) (a d : ℤ) (x : Grid g target) (i t : ℤ) :
    load (row f b a d) x i t = a*x.count b f i (t-d) := by
  rw [load,row,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset,Finset.sum_filter,Grid.count,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hit : e ∈ f <;> simp [hit,term,lamp]

end Spur

namespace Trial
open Spur

/-- One private field per phase; repeat the same list at the second
phase of an equality. -/
def inputs : Trial g target → List (Spur g target)
  | .count => row Set.univ false 1 0
  | .clash => pair .wake 1 ++ pair .close 1
  | .copy s => ⟨some s.val,1,0,0⟩ :: row s.val.1.driver false (-1) 0
  | .net v => row (Grid.outgoing v) false 1 0 ++ row (Grid.incoming v) true (-1) 1
  | .chain w => [⟨some (w,false),1,-1,0⟩,⟨some (w,true),-1,0,Pace.J⟩]
  | .pin v => ⟨none,1,-(v:ℤ),0⟩ :: pair (.report v) (-1)

theorem private_sum (u : Trial g target) (x : Grid g target) (i t : ℤ) :
    load u.inputs x i t = read x i t u := by
  cases u with
  | count =>
    rw [inputs,row_eq,read,sub_zero,one_mul]
    simp [Grid.count,Grid.total,master,lamp]
  | clash => rw [inputs,join,pair_eq,pair_eq,one_mul,one_mul,read,Grid.clash]
  | copy s =>
    rw [inputs,load,List.map_cons,List.sum_cons,← load,row_eq,term,read,Grid.link,
      sub_zero,sub_zero,one_mul,neg_one_mul,sub_eq_add_neg]
  | net v =>
    rw [inputs,join,row_eq,row_eq,one_mul,neg_one_mul,sub_zero,read,Grid.net]
    exact (sub_eq_add_neg ..).symm
  | chain w => simp [inputs,load,term,read,Grid.chain,sub_eq_add_neg]
  | pin v =>
    rw [inputs,load,List.map_cons,List.sum_cons,← load,pair_eq,term,read,Grid.verify,
      sub_neg_eq_add,sub_zero,one_mul,neg_one_mul,sub_eq_add_neg]

end Trial
end

end Planar.Relay
