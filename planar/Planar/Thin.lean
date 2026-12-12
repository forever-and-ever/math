import Planar.Triple

/-!
# A two is not always a three-fifths exit

In units of ink the exit reads two modulo p, but differs from two
at order exactly two. On each competing branch the error has a different
order. The charge exposes the mismatch before the table is loaded.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The first nonzero term, if any, is not at order two. -/
def Thin (x : Int) := P^2 ∣ ink*x → P^3 ∣ ink*x

theorem Thin.single {k : Nat} {x y : Int} (ne : k≠2)
    (eq : x=P^k*y) (unit : ¬P ∣ y) : Thin x := by
  intro hit
  rw [eq,mul_left_comm ink] at hit ⊢
  by_cases lt : k<2
  · have short := (pow_dvd_pow P (by omega : k+1≤2)).trans hit
    obtain ⟨z,e⟩ := short
    rw [pow_succ,mul_assoc (P^k) P] at e
    have bad : P ∣ ink*y := ⟨z,mul_left_cancel₀ (pow_ne_zero _ (by decide : P≠0)) e⟩
    exact False.elim (unit ((codingPrime_isPrime.int_dvd_mul bad).resolve_left (by decide)))
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem Thin.sum {k l : Nat} {x y z : Int} (ne : k≠l) (left : k≠2) (right : l≠2)
    (eq : x=P^k*y+P^l*z) (uy : ¬P ∣ y) (uz : ¬P ∣ z) : Thin x := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [factor lt.le, mul_assoc,← mul_add] at eq
    exact single left eq (fun h => uy ((dvd_add_left
      (dvd_mul_of_dvd_left (power_hit (by omega)) _)).mp h))
  · rw [factor lt.le,mul_assoc,← mul_add] at eq
    exact single right eq (fun h => uz ((dvd_add_right
      (dvd_mul_of_dvd_left (power_hit (by omega)) _)).mp h))

private theorem Thin.exclude {D B : Int} (short : Thin (D-2*B)) (u : Fresh B) :
    ¬P^3 ∣ ink*D-H*B := by
  intro hit
  let a := (H-2*ink)/P^2
  have expand : ink*(D-2*B)=(ink*D-H*B)+P^2*(a*B) := by
    rw [← mul_assoc (P^2),show P^2*a=H-2*ink by unfold a; decide]
    ring
  have back := short (by rw [expand]; exact dvd_add ((pow_dvd_pow P (by decide : 2≤3)).trans hit) (dvd_mul_right _ _))
  rw [expand] at back
  have fail := (dvd_add_right hit).mp back
  obtain ⟨z,eq⟩ := fail
  rw [show P^3=P^2*P by ring,mul_assoc (P^2) P] at eq
  have bad : P ∣ a*B := ⟨z,mul_left_cancel₀ (pow_ne_zero _ (by decide : P≠0)) eq⟩
  exact u.unit ((codingPrime_isPrime.int_dvd_mul bad).resolve_left (by unfold a; decide))

theorem Test.false_two (t : Test) {q : Chart} {i : Phase} {A B D : Int} {k : Nat}
    (s : Test.Silent q) (pos : 0<k) (u : Fresh B) (eq : A=P^k*D)
    (low : P ∣ D-2) (short : Thin (D-2*B)) : t.start q i ink A B ⤳ dead := by
  let j := ahead i (k-1)
  have scan := t.quiet s.quiet ink pos u.unit eq rfl (i := i)
  obtain ⟨only,_,value⟩ := s.exit j
  have see := signal_head q j u.unit (unit_digit u low) (by rw [value]; decide) (by rw [value]; decide)
  rw [value,zero_add] at see
  refine scan.thenDo ⟨?_,False.elim⟩
  rintro n ⟨h,hist,hit⟩
  obtain ⟨a,mem,m,_,tail⟩ := hit.options hist see only
  obtain rfl := List.mem_singleton.mp mem
  let E := ink*D-H*B
  have cut := cut_pulse (q := q) (i := j) (s := ink) (d := H) (t := 1)
    (D := D) (B := B) (U := E) (by unfold E; ring)
  rw [s.empty,zero_add] at cut
  have port : SameLine ((Pipe.port H 0 1 1 (by decide) (by decide)).act (ray 1 E B))
      (ray 1 E (ink*D)) := by
    rw [Pipe.port,ray,wire,Pipe.change_act]
    exact scaled (s := 1) (by decide) (by ring) (by unfold E; ring)
  have move := Pipe.follow cut (Pipe.follow (g := Key.pay t.board .three) port (SameLine.refl ((Key.pay t.board .three).act
    (ray 1 E (ink*D)))))
  have rest := tail.transfer move
  rw [Key.pay,Pipe.chain_act] at rest
  have den : ¬P ∣ ink*D := by
    intro bad
    have dv := (codingPrime_isPrime.int_dvd_mul bad).resolve_left (by decide)
    exact (by decide : ¬P ∣ (2:Int)) ((dvd_sub_right dv).mp low)
  have nz := (Pipe.drain (t.board.fee .three)).nz (wire_nonzero 0 1 E den)
  have live := t.board.load.back nz (rest.localAt (t.board.load.nz nz))
  exact short.exclude u ((pow_dvd_pow P ((by decide : 3≤100).trans
    ((t.board.margin .three).trans (Nat.le_succ _)))).trans (Pipe.drain_dvd den live))

end Planar.Sieve
