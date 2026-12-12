import Planar.Forced

/-!
# A zero in the middle of a guess

The leading periodic marker in the third branch is physically a zero.
The next digit rules out 10000 and 10(−1) across this boundary.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- A following digit incompatible with either long prefix. -/
abbrev Clear (z : Int) : Prop :=
  Window.fits [ink,0,z] Key.stop = false ∧ enabled [ink,0,z] = [.one]

/-- The next digit cannot continue a long prefix. -/
def Lit (v : Vec2) := ∃ z, Sees v z ∧ Clear z

theorem Lit.start {s A B D : Int} {n : Nat} (hn : 0 < n) (unit : ¬P ∣ B)
    (d : Int) (nz : Clear (Q+s*d)) (eq : A=P^n*D) (stamp : P ∣ D-d*B) :
    Lit (wire Q s A B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [eq]
  cases k with
  | zero => exact ⟨_,track_head unit stamp,nz⟩
  | succ k => exact ⟨_,track_sees _ _ unit _,by decide⟩

namespace Test
variable (t : Test) {s A B U : Int} {n : Nat}

theorem turn (pos : 0 < n) (unit : ¬P ∣ B) (d r : Int) (side : s*d= -ink)
    (bad : Blocked (s*d) r) (low : P ∣ U) (eq : A=P^n*(d*B+U))
    (next : Lit (wire Q s U B)) :
    t.run (wire Q s A B) ⤳ t.run (wire Q s U B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq]
  obtain ⟨z,seen,nz⟩ := next
  have shift : Q+s*d=P*Q := by rw [side,ink_def]; ring
  have stamp : P ∣ d*B+U-d*B := by simpa using low
  let here := track s (d*B+U) B 0
  have showDigit : Sees here 0 := by
    obtain ⟨x,y,hy,sub,line⟩ := track_head (s := s) unit stamp
    refine ⟨x,y,hy,?_,line⟩
    rw [shift] at sub
    simpa using dvd_add sub (dvd_mul_of_dvd_left (dvd_mul_right P Q) y)
  have cut : SameLine ((Pipe.cut 0).act here) (wire Q s U B) := by
    unfold here
    rw [track, wire, Pipe.cut_act, wire]
    refine scaled (s := P) (by decide) ?_ rfl
    linear_combination P*B*shift
  have win : Window here [0,z] := .cons showDigit cut (.cons seen (.refl _) (.nil _))
  have mark : ¬P ∣ Q+s*d-ink := by rw [shift]; decide
  refine (t.forced unit stamp mark ⟨_,win,nz⟩ bad k).thenDo ?_
  refine Reader.single (a := .zero) showDigit (by change ¬ P ∣ 0-ink; decide) ?_ ?_
  · change (Key.all.filter fun a => decide (P ∣ 0-a.guard)) = [.zero]
    decide
  · rw [t.rotate (.inl rfl)]; exact cut

end Test
end Planar.Sieve
