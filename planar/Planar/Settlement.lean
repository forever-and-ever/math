import Planar.Motion

/-!
# Authentication by column spacing

Modulo one slot the arithmetic equation has no wrap-around. Outside
the cleanup column, the same is true modulo a counter stride. The only
possible exception is harmless: any arrival in the cleanup column could
have been reached by cleanup alone.
-/

namespace Planar.Street
open Mortality OneCounter Sieve
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-- Arithmetic relation between addresses, with the step fee included. -/
def Call (r : Ratio) (n m : Nat) := r.den*(m+fee r)=r.num*n

variable {r : Ratio} {n m x y l j c d : Nat}

private theorem split {r a b u v : Nat}
    (eq : r*u+a=r*v+b) (lo : a<r) (hi : b<r) : u=v ∧ a=b := by
  have same : u=v := by
    rcases lt_trichotomy u v with lt|e|gt
    · have h := Nat.mul_le_mul_left r lt
      rw [Nat.mul_succ] at h
      omega
    · exact e
    · have h := Nat.mul_le_mul_left r gt
      rw [Nat.mul_succ] at h
      omega
  subst v
  exact ⟨rfl,Nat.add_left_cancel eq⟩

private theorem separate (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (act : Call r n m) :
    (slots*(r.num*(x+1))+r.num*l=slots*(r.den*(y+1))+(r.den*j+r.num*last)) ∧
      r.den*d+r.num*origin r=r.den*12+r.num*c := by
  have src := p.bound
  have dst := q.bound
  refine split (r := width) ?_ ?_ ?_
  · cases r <;>
      norm_num [Code,Call,Ratio.den,Ratio.num,fee,bias,scale,stride,width,slots,origin,last]
        at a b act ⊢ <;> linarith only [a,b,act]
  · cases r <;> norm_num [Ratio.den,Ratio.num,origin,width] <;> omega
  · cases r <;> norm_num [Ratio.den,Ratio.num,width] <;> omega

theorem forced (a : Code n x l c) (p : Site x l c)
    (b : Code m y j d) (q : Site y j d) (act : Call r n m) :
    (j%4=0 ∧ d=input 278) ∨
    ∃ s ≤ 278, l=last ∧ c=key r s ∧ j=0 ∧ d=input s ∧ Effect r x y := by
  by_cases high : last<j
  · exact .inl (q.ridge high)
  right
  obtain ⟨eq,align⟩ := separate a p b q act
  have src : l≤last := by
    by_contra! big
    have corner := (p.ridge big).2
    cases r <;> norm_num [Ratio.den,Ratio.num,origin,input] at align corner <;> omega
  have lo : r.num*l < slots := by
    unfold last at src
    cases r <;> norm_num [Ratio.num,slots] <;> omega
  have hi : r.den*j+r.num*last < slots := by
    unfold last at high
    cases r <;> norm_num [Ratio.num,Ratio.den,slots,last] <;> omega
  obtain ⟨update,seat⟩ := split eq lo hi
  obtain ⟨slot,rfl⟩ : l=last ∧ j=0 := by
    cases r <;> simp only [Ratio.num,Ratio.den] at seat <;> omega
  have low : d<240000 := by
    have wide := p.bound.2
    cases r <;> norm_num [Ratio.den,Ratio.num,origin] at align <;> linarith only [align,wide]
  rcases q.across rfl with ⟨s,hs,rfl⟩ | ⟨k,t,ht,rfl⟩ | rfl
  · refine ⟨s,hs,slot,?_,rfl,rfl,update.symm⟩
    cases r <;> norm_num [key,origin,pitch,input,Ratio.den,Ratio.num] at align ⊢ <;> linarith only [align]
  · have := key_bound k ht
    omega
  · unfold goal at low; omega

theorem move_cut {z : Nat} (h : n=r.den*z) (bill : m+program.board.fee r=r.num*z) :
    Call r n m := by
  unfold Call
  rw [show m+fee r=r.num*z from bill,h]
  ring

theorem settle {s : Nat} (a : Code n x last (key r s)) (p : Site x last (key r s))
    (b : Code m y 0 (input s)) (q : Site y 0 (input s)) (act : Effect r x y) :
    program.Step n m := by
  have size := a.size p
  have pos := b.size q
  have multiple : r.den ∣ n := by
    norm_num [Code,scale,stride,width,slots] at a
    cases r <;> simp only [Ratio.den] <;> omega
  obtain ⟨z,eq⟩ := multiple
  refine ⟨.contract r (d := z) ?_ (by omega) eq ?_,y,0,input s,b,q⟩
  · cases r <;> simp only [Ratio.den] at eq <;> omega
  · change m+fee r=r.num*z
    cases r <;>
      norm_num [Code,Effect,Ratio.den,Ratio.num,key,origin,pitch,input,scale,stride,slots,
        width,bias,last,fee] at a b act eq ⊢ <;> omega

end Planar.Street
