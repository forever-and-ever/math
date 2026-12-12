import Planar.Unwind

/-!
# Writing a label

A factor of six guarantees that both divisions are exact in either
spelling of a bit. The closing UV removes that factor.
-/

namespace Planar.Drum
open Mortality Sieve OneCounter

/-- State of the logical arithmetic graph. -/
structure Point where
  /-- Position within the eighteen-beat instruction. -/
  phase : Nat
  /-- Register, read modulo the 59-digit width. -/
  word : Nat
  /-- Positive integer storing the two counters and the clock. -/
  count : Nat

/-- Edges are filtered at their destination. -/
def Step (p q : Point) :=
  (∃ r, Stroke r p.phase p.word p.count q.phase q.word q.count) ∧ Live q.phase q.word q.count

/-- Word of inverse arithmetic operations. -/
abbrev Travel := Reaches Step

variable {b i m s t u v x y w z c : Nat}

theorem second (x : Nat) : ∃ v, x ≡ 2*v [MOD width] := by
  let a := 86736173798840354720596224069595336914063
  have eq : 1 ≡ 2*a [MOD width] := by decide
  exact ⟨a*x,by simpa only [one_mul,mul_assoc] using eq.mul_right x⟩

theorem third (x : Nat) : ∃ v, x ≡ 3*v [MOD width] := by
  let a := 57824115865893569813730816046396891276042
  have eq : 1 ≡ 3*a [MOD width] := by decide
  exact ⟨a*x,by simpa only [one_mul,mul_assoc] using eq.mul_right x⟩

theorem putZero (hi : i<17)
    (finish : Live (beat (i+1)) (25*u+6) (6*(25*x))) :
    Travel ⟨beat i,u,6*x⟩ ⟨beat (i+1),25*u+6,6*(25*x)⟩ := by
  obtain ⟨first,_,_,mid,_⟩ := interiors hi.le
  obtain ⟨v,left⟩ := second (5*u)
  obtain ⟨w,right⟩ := third (5*v+3)
  have uv := uv_ink left right
  have start : Step ⟨beat i,u,6*x⟩ ⟨afterU i,v,15*x⟩ :=
    ⟨⟨.two,rfl,left,by change 5*(6*x)=2*(15*x); omega⟩,first.live _ _⟩
  have next : Step ⟨afterU i,v,15*x⟩ ⟨afterUV i,w,25*x⟩ :=
    ⟨⟨.three,rfl,right,by change 5*(15*x)=3*(25*x); omega⟩,(mid hi).live _ _⟩
  obtain ⟨_,_,_,_,_,_,_,_,done,_⟩ := diagram hi.le
  refine .tail (.tail (Reaches.single start) next) ⟨⟨.six,(done hi).2.2,?_,(one_mul _).symm⟩,finish⟩
  change 6*w+0 ≡ 1*(25*u+6) [MOD width]
  rw [one_mul,add_zero]
  exact uv.symm

theorem putOne (hi : i<17)
    (finish : Live (beat (i+1)) (25*u+15) (6*(25*x))) :
    Travel ⟨beat i,u,6*x⟩ ⟨beat (i+1),25*u+15,6*(25*x)⟩ := by
  obtain ⟨_,first,mid,_⟩ := interiors hi.le
  obtain ⟨v,left⟩ := third (5*u+3)
  have start : Step ⟨beat i,u,6*x⟩ ⟨afterV i,v,10*x⟩ :=
    ⟨⟨.three,rfl,left,by change 5*(6*x)=3*(10*x); omega⟩,first.live _ _⟩
  have next : Step ⟨afterV i,v,10*x⟩ ⟨afterVH i,10*u+6,6*(10*x)⟩ := by
    refine ⟨⟨.six,rfl,?_,(one_mul _).symm⟩,mid.live _ _⟩
    change 6*v+0 ≡ 1*(10*u+6) [MOD width]
    rw [one_mul,add_zero,show 10*u+6=2*(5*u+3) by ring,show 6*v=2*(3*v) by ring]
    exact (left.mul_left _).symm
  obtain ⟨_,_,_,_,_,_,_,done,_⟩ := diagram hi.le
  rw [if_neg hi.ne] at done
  refine .tail (.tail (Reaches.single start) next) ⟨⟨.two,done,?_,?_⟩,finish⟩
  · change 5*(10*u+6)+0 ≡ 2*(25*u+15) [MOD width]
    rw [show 5*(10*u+6)+0=2*(25*u+15) by ring]
  · change 5*(6*(10*x))=2*(6*(25*x)); omega

theorem Script.route (script : Script i m) (cap : i≤17)
    (check : i=17 → Live (beat i) (25^i*u+m) (6*(25^i*x))) :
    Travel ⟨beat 0,u,6*x⟩ ⟨beat i,25^i*u+m,6*(25^i*x)⟩ := by
  induction script with
  | nil =>
    simp only [pow_zero,one_mul,add_zero]
    exact .refl _
  | @next i m b prev bit ih =>
    have prefixPath := ih (by omega) (by omega)
    have ok : Live (beat (i+1)) (25^(i+1)*u+(25*m+(6+9*b))) (6*(25^(i+1)*x)) := by
      rcases lt_or_eq_of_le cap with early|lastBit
      · exact ((interiors cap).2.2.2.2.1 early).live _ _
      · exact check lastBit
    rw [pow_succ',Nat.mul_assoc,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add] at ok ⊢
    rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
    · exact prefixPath.trans (putZero cap ok)
    · exact prefixPath.trans (putOne cap ok)

theorem sealLabel (u x a t z : Nat) (eq : u=25^17*a+message t z) :
    ∃ v, 6*v ≡ 25*u+6 [MOD width] ∧ Travel ⟨beat 17,u,6*x⟩ ⟨0,v,25*x⟩ := by
  obtain ⟨w,left⟩ := second (5*u)
  obtain ⟨v,right⟩ := third (5*w+3)
  have code := (uv_ink left right).symm
  have mark : 6*v ≡ card t [MOD 5^22] := by
    rw [eq] at code
    exact (code.of_dvd (by decide)).trans (written_label _ _ _)
  have start : Step ⟨beat 17,u,6*x⟩ ⟨afterU 17,w,15*x⟩ :=
    ⟨⟨.two,rfl,left,by change 5*(6*x)=2*(15*x); omega⟩,
      (interiors (by decide : 17≤17)).1.live _ _⟩
  exact ⟨v,code,.tail (Reaches.single start)
    ⟨⟨.three,last,right,by change 5*(15*x)=3*(25*x); omega⟩,ready t _ mark⟩⟩

end Planar.Drum
