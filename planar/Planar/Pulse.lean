import Planar.Ribbon

/-!
# Reading a table block

Only a +1 pulse can survive, and only at an aligned nonblank address.
A −1 pulse can turn a blank into a one, but it then makes the first bit
of the next header negative.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape

variable {r : Ribbon} {t : Test} {n i : Nat} {x y u d : Int} {b : Bool}

/-- The carry may modify the first header bit after an aligned pulse. -/
def Visiting (r : Ribbon) (t : Test) (n i : Nat) (x y : Int) :=
  ∃ b h, (b=true → 8 ∣ i) ∧ Flag.Ready h ∧ Hit t n h (r.frame i b x y)

theorem Visiting.sweep (run : r.Visiting t n i x y) (safe : ¬P ∣ y) :
    ∃ h f, (f=Flag.bar ∨ f=.full ∨ f=.seal) ∧ (f=.seal → r.cell i=.endMark) ∧ f.bits <:+ h ∧
      Hit t n h (r.pulse i x y) := by
  obtain ⟨b,l,ok,guard,win⟩ := run
  rw [r.atHeader i ok] at win
  have scan := win.sweep (guard.quietBits (f := r.head i b)) (wrapped _ _ (r.unit safe))
  refine ⟨_,r.head i b,?_,?_,List.suffix_append _ _,scan⟩
  · unfold head; cases b <;> cases r.cell i <;> decide
  · unfold head; cases b <;> cases r.cell i <;> decide

theorem top_eq (r : Ribbon) (i : Nat) (eq : x=d*y+Z*u) :
    r.top i x y=ink*((r.cell i).bit-d)*(r.base*y)+
      P*((r.word (i+1)+ink*d*r.base)*y+P^10*(tilt*u)*r.base) := by
  rw [top,tilt,eq,Z]; ring

theorem watch (r : Ribbon) (i : Nat) (safe : ¬P ∣ y) (eq : x=d*y+Z*u) (small : |d|<100) :
    Reads (r.pulse i x y) ((r.cell i).bit-d) := by
  have := (r.cell i).small
  have := abs_lt.mp small
  refine ⟨⟨_,_,r.unit safe,?_,.refl _⟩,by omega,by omega⟩
  rw [r.top_eq i eq,add_sub_cancel_left]
  exact dvd_mul_right _ _

private theorem reject {h : List Bool} {v : Int} {f : Flag} (run : Hit t n (h++[b]) ((Pipe.cut (dye b)).act (integerVector u v)))
    (last : f.bits <:+ h)
    (safe : ¬P ∣ v)
    (low : P^2 ∣ u-dye b*v-P*(ink*(-1)*v)) : False := by
  obtain ⟨m,eq⟩ := low
  let y := ink*(-1)*v+P*m
  have same : SameLine ((Pipe.cut (dye b)).act (integerVector u v)) (integerVector y v) := by
    rw [Pipe.cut_act]
    exact scaled (s := P) (by decide) (by unfold y; linear_combination eq) rfl
  have see : Reads (integerVector y v) (-1) := by
    refine ⟨⟨_,_,safe,?_,.refl _⟩,by decide,by decide⟩
    unfold y
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨bit,eq,_⟩ := (run.transfer same).alone see (Flag.next last b).safe
  split at eq <;> omega

private theorem negative {h : List Bool} {f : Flag}
    (last : f.bits <:+ h) (safe : ¬P ∣ y) (base : (r.cell i).bit=0)
    (eq : x= -1*y+Z*u)
    (run : Hit t n (h++[true]) ((Pipe.cut (dye true)).act (r.pulse i x y))) : False := by
  refine reject run last (r.unit safe) ?_
  obtain ⟨v,hv⟩ := r.clear (i+1)
  rw [r.top_eq i eq,base,hv,show dye true=ink by rfl]
  exact ⟨v*y+P^9*(tilt*u)*r.base,by ring⟩

theorem Visiting.test (run : r.Visiting t n i x y) (safe : ¬P ∣ y) (eq : x=d*y+Z*u)
    (nz : d≠0) (small : |d|<100) : d=1 ∧ r.cell i≠.blank := by
  obtain ⟨h,f,table,mark,last,hit⟩ := run.sweep safe
  have read := hit.reading last (r.watch i safe eq small)
  have bounds := (r.cell i).small
  have bits (b : Bool) (val : (r.cell i).bit-d=if b then 1 else 0)
      (next : Hit t n (h++[b]) ((Pipe.cut (dye b)).act (r.pulse i x y))) :
      d=1 ∧ r.cell i≠.blank := by
    cases b with
    | true =>
      have one : d= -1 := by rw [if_pos rfl] at val; omega
      exact (negative last safe (by rw [if_pos rfl] at val; omega) (one ▸ eq) next).elim
    | false =>
      rw [if_neg (by decide : false≠true)] at val
      refine ⟨by omega,fun h => ?_⟩
      rw [h,show Cell.blank.bit=0 by rfl] at val; omega
  rcases table with rfl|rfl|rfl
  · cases read with | bit b val next => exact bits b val next
  · cases read with | bit b val next => exact bits b val next
  · cases read with
    | bit b val next => exact bits b val next
    | endMark val =>
      rw [mark rfl,show Cell.endMark.bit=0 by rfl] at val
      exact ⟨by omega,by rw [mark rfl]; decide⟩

/-- Upon reading a data digit the new fraction is (x/y−d)/Z. -/
theorem drop (r : Ribbon) (i : Nat) (eq : x=d*y+Z*u) {c : Bool} (step : ink*d=dye c)
    (bit : ink*((r.cell i).bit-d)=dye b) :
    SameLine ((Pipe.cut (dye b)).act (r.pulse i x y)) (r.frame (i+1) c u y) := by
  rw [pulse,Pipe.cut_act,r.top_eq i eq,bit,step,add_sub_cancel_left,frame,num]
  exact scaled (s := P) (by decide) rfl rfl

/-- The two ordinary cases: no pulse, or a pulse on a free cell. -/
def Ordinary (r : Ribbon) (i : Nat) (d : Int) := d=0 ∨ d=1 ∧ r.cell i=.free

theorem Ordinary.bits (ok : r.Ordinary i d) :
    |d|<100 ∧ ink*d=dye (decide (d=1)) ∧ (d=1 → 8 ∣ i+1) ∧
      ∃ b : Bool, (r.cell i).bit-d=if b then 1 else 0 := by
  rcases ok with rfl|⟨rfl,cell⟩
  · refine ⟨by decide,by decide,by omega,?_⟩
    cases r.cell i <;> decide
  · refine ⟨by decide,by decide,fun _ => r.spaced i (by rw [cell]; decide),?_⟩
    rw [cell]; decide

theorem Visiting.advance (run : r.Visiting t n i x y) (safe : ¬P ∣ y)
    (eq : x=d*y+Z*u) (ok : r.Ordinary i d) : r.Visiting t n (i+1) u y := by
  obtain ⟨h,f,table,_,last,hit⟩ := run.sweep safe
  obtain ⟨low,step,next,b,bits⟩ := ok.bits
  have read := hit.reading last (r.watch i safe eq low)
  have tail (a : Bool) (val : (r.cell i).bit-d=if a then 1 else 0)
      (go : Hit t n (h++[a]) ((Pipe.cut (dye a)).act (r.pulse i x y))) :
      r.Visiting t n (i+1) u y := by
    refine ⟨decide (d=1),_,fun m => next (of_decide_eq_true m),Flag.next last a,
      go.transfer (r.drop i eq step ?_)⟩
    rw [val,dye,mul_ite,mul_one,mul_zero]
  rcases table with rfl|rfl|rfl
  · cases read with | bit a val go => exact tail a val go
  · cases read with | bit a val go => exact tail a val go
  · cases read with
    | bit a val go => exact tail a val go
    | endMark val => split at bits <;> omega

theorem restore (eq : x=d*y+Z*u) (ok : r.Ordinary i d) (prior : b → 8 ∣ i)
    (win : Replays t (r.frame (i+1) (decide (d=1)) u y)) :
    Replays t (r.frame i b x y) := by
  obtain ⟨_,step,_,a,val⟩ := ok.bits
  refine Test.prefix_bits (r.head i b).bits _ ((t.same _ (r.peel i prior x y)).2 ?_)
  exact Test.write a ((t.same _ (r.drop i eq step (by rw [val,dye,mul_ite,mul_one,mul_zero]))).2
    (win.prior _))

end Planar.Sieve.Ribbon
