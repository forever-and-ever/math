import Planar.Numbering

/-!
# Translation by a slot or by a column

A horizontal move stays in its slot. A vertical move carries only at
the very top of the cleanup column.
-/

namespace Planar.Street
open Mortality OneCounter Sieve
variable {n m x l c y j d : Nat}

theorem slide_decode (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (eq : n=m+program.board.skip) :
    x=y ∧ l=j ∧ d=c+1 := by
  have left := p.bound
  have right := q.bound
  change n=m+scale at eq
  norm_num [Code,scale,stride,width,slots] at a b eq
  omega

theorem slide_encode (a : Code n x l c) (b : Code m x l (c+1)) (q : Site x l (c+1)) :
    program.Step n m := by
  have size := b.size q
  refine ⟨.slide (by omega) ?_,x,l,c+1,b,q⟩
  change n=m+scale
  norm_num [Code,scale,stride,width,slots] at a b ⊢
  omega

theorem rise_decode (a : Code n x l c) (p : Site x l c)
    (b : Code (n+program.board.rise) y j d) (q : Site y j d) :
    c=d ∧ (y=x ∧ j=l+1 ∨ y=x+1 ∧ j=0 ∧ c=input 278) := by
  have left := p.bound
  have right := q.bound
  change Code (n+scale*width) y j d at b
  norm_num [Code,scale,stride,width,slots] at a b
  by_cases high : last<l
  · have extra := p.ridge high
    omega
  · unfold last at high
    omega

theorem rise_encode (a : Code n x l c) (b : Code m y j c) (q : Site y j c)
    (eq : y=x ∧ j=l+1 ∨ y=x+1 ∧ l=slots-1 ∧ j=0) : program.Step n m := by
  have same : m=n+scale*width := by
    norm_num [Code,scale,stride,width,slots] at a b eq ⊢
    omega
  exact ⟨same.symm ▸ (Move.grow : Move program.board n (n+scale*width)),y,j,c,b,q⟩

end Planar.Street
