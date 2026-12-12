import Planar.Numbering

/-!
# Numerical motion

A decrement of one full slot cannot cross the lower boundary: the last
slot of the preceding counter is empty. The four-slot rise can cross the
upper boundary only from the extended halt column.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

variable {n m x l c y j d : Nat}

theorem slide_decode {e : Bool} (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (eq : n=m+program.board.skip e) :
    x=y ∧ (if e then l=j+1 ∧ c=d else l=j ∧ d=c+1) := by
  have left := p.bound
  have right := q.bound
  have lanes := q.lanes
  change n=m+(if e then scale*width else scale) at eq
  norm_num [Code,scale,stride,width,slots] at a b
  cases e <;> norm_num [scale,width] at eq ⊢ <;> omega

theorem slide_encode (e : Bool) (a : Code n x l c) (b : Code m x j d) (q : Site x j d)
    (eq : if e then l=j+1 ∧ c=d else l=j ∧ d=c+1) :
    program.Step n m := by
  have size := b.size q
  refine ⟨.slide e (by omega) ?_,x,j,d,b,q⟩
  change n=m+(if e then scale*width else scale)
  norm_num [Code,scale,stride,width,slots] at a b
  cases e <;> norm_num [scale,width] at eq ⊢ <;> omega

theorem rise_decode (a : Code n x l c) (p : Site x l c)
    (b : Code (n+program.board.rise) y j d) (q : Site y j d) :
    c=d ∧ (y=x ∧ j=l+4 ∨ y=x+1 ∧ j=0 ∧ c=input 278) := by
  have left := p.bound
  have right := q.bound
  have lanes := p.lanes
  change Code (n+scale*(4*width)) y j d at b
  norm_num [Code,scale,stride,width,slots] at a b
  by_cases high : last<l
  · have extra := p.ridge high
    omega
  · unfold last at high
    omega

theorem rise_encode (a : Code n x l c) (b : Code m y j c) (q : Site y j c)
    (eq : y=x ∧ j=l+4 ∨ y=x+1 ∧ l=slots-4 ∧ j=0) : program.Step n m := by
  have same : m=n+scale*(4*width) := by
    norm_num [Code,scale,stride,width,slots] at a b eq ⊢
    omega
  exact ⟨same.symm ▸ (Move.grow : Move program.board n (n+scale*(4*width))),y,j,c,b,q⟩

end Planar.Street
