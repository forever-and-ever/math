import Planar.Forced

/-!
# Markers that are also rotations

In the second chart the markers for a third and for two fifths
are literally the digits 0 and 2. The digit following either is
never zero. Thus none of 1000, 120 and 200 can start across them.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The next digit cannot continue the synchronization pattern. -/
def Lit (v : Vec2) := ∃ z, Sees v z ∧ ¬P ∣ z

theorem Lit.start {s A B D : Int} {n : Nat} (hn : 0 < n) (unit : ¬P ∣ B)
    (d : Int) (nz : ¬P ∣ Q+s*d) (eq : A=P^n*D) (stamp : P ∣ D-d*B) :
    Lit (wire Q s A B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [eq]
  cases k with
  | zero => exact ⟨_,track_head unit stamp,nz⟩
  | succ k => exact ⟨_,track_sees _ _ unit _,by decide⟩

private theorem no_zero {z : Int} (nz : ¬P ∣ z) (xs : List Int) :
    Window.fits [z] (0::xs) = false := by
  have h : z ≠ 0 := fun e => nz (e ▸ dvd_zero _)
  simp [Window.fits, h, nz]

private theorem safe {z g : Int} (nz : ¬P ∣ z) (label : g=0 ∨ g=2*ink) :
    Window.fits [ink,g,z] Key.stop = false ∧ enabled [ink,g,z] = [.one] := by
  rcases label with rfl | rfl
  · have eq : enabled [ink,0,z] = enabled [ink,0,ink] := by
      refine List.filter_congr fun a _ => ?_
      cases a with
      | agree => exact no_zero nz [0]
      | _ => rfl
    rw [eq]
    exact ⟨rfl, rfl⟩
  · have eq : enabled [ink,2*ink,z] = enabled [ink,2*ink,ink] := by
      refine List.filter_congr fun a _ => ?_
      cases a with
      | issue op => exact no_zero nz []
      | _ => rfl
    rw [eq]
    exact ⟨no_zero nz [], rfl⟩

private theorem alone {z : Int} (nz : ¬P ∣ z) : enabled [2*ink,z] = [.two] := by
  have eq : enabled [2*ink,z] = enabled [2*ink,ink] := by
    refine List.filter_congr fun a _ => ?_
    cases a with
    | twins => exact no_zero nz [0]
    | _ => rfl
  rw [eq]
  rfl

namespace Test
variable (t : Test) {s A B U : Int} {n : Nat}

theorem turn (pos : 0 < n) (unit : ¬P ∣ B) (d r : Int)
    (side : s*d= -ink ∨ s*d=ink)
    (bad : Blocked (s*d) r) (low : P ∣ U) (eq : A=P^n*(d*B+U))
    (next : Lit (wire Q s U B)) :
    t.run (wire Q s A B) ⤳ t.run (wire Q s U B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq]
  obtain ⟨z,seen,nz⟩ := next
  let g := Q*(1-P)+s*d
  have label : g=0 ∨ g=2*ink := by unfold g; rw [← ink_def]; rcases side with h|h <;> simp [h, two_mul]
  have stamp : P ∣ d*B+U-d*B := by simpa using low
  let here := track s (d*B+U) B 0
  have showDigit : Sees here g := by
    obtain ⟨x,y,hy,sub,line⟩ := track_head (s := s) unit stamp
    refine ⟨x,y,hy,?_,line⟩
    rw [show x-g*y=x-(Q+s*d)*y+P*(Q*y) by unfold g; ring]
    exact dvd_add sub (dvd_mul_right _ _)
  have cut : SameLine ((Pipe.cut g).act here) (wire Q s U B) := by
    unfold here
    rw [track, wire, Pipe.cut_act, wire]
    exact scaled (s := P) (by decide) (by unfold g; ring) rfl
  have win : Window here [g,z] := .cons showDigit cut (.cons seen (.refl _) (.nil _))
  have shield : Shield here := ⟨_,win,safe nz label⟩
  have off : ¬P ∣ g-ink := by rcases label with h|h <;> rw [h] <;> decide
  have mark : ¬P ∣ Q+s*d-ink := by
    intro h
    exact off (show P ∣ g-ink by
      rw [show g-ink=(Q+s*d-ink)-P*Q by unfold g; ring]
      exact dvd_sub h (dvd_mul_right _ _))
  refine (t.forced unit stamp mark shield bad k).thenDo ?_
  rcases label with h|h
  · rw [h] at cut showDigit
    refine Reader.single (a := .zero) showDigit (by change ¬ P ∣ 0-ink; decide) ?_ ?_
    · change (Key.all.filter fun a => decide (P ∣ 0-a.guard)) = [.zero]
      decide
    · rw [t.rotate (.inl rfl)]; exact cut
  · rw [h] at cut win
    have move : SameLine ((t.reader.deck.tile .two).act here) (wire Q s U B) := by
      rw [t.rotate (.inr (.inr rfl))]; exact cut
    refine ⟨fun n hit => ?_,t.send move⟩
    rcases t.options win hit with stop | ⟨a,ha,m,lt,rest⟩
    · exact False.elim (Bool.false_ne_true stop.1)
    · obtain rfl : a = .two := by simpa [alone nz] using ha
      exact Reader.Hit.weaken lt.le (rest.transfer move)

end Test
end Planar.Sieve
