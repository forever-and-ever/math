import Planar.Guess

/-!
# Forced scans in the guess chart

Unless a marker admits the first or the second split, attempting a split
only postpones the wrong digit. Its value after the split is still fixed,
independently of the number of blanks consumed.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The first digit after a premature split is recognized by no instruction. -/
abbrev Blocked (s r : Int) : Prop := s = 3*C*r ∧ Only (G*r) []

namespace Test
variable (t : Test) {B s d D U A r : Int} {n : Nat}

private theorem blocked (unit : ¬P ∣ B) (stamp : P ∣ D-d*B)
    (bad : Blocked (s*d) r) (hn : 0 < n) : t.leave s D B n ⤳ dead := by
  let T := P^n*D
  let L := 3*C*B-s*T
  have hit : P ∣ T := dvd_mul_of_dvd_left (power_hit hn) _
  have live : ¬P ∣ L := by
    intro h
    have mul := (dvd_sub_left (dvd_mul_of_dvd_right hit s)).mp h
    exact unit ((codingPrime_isPrime.int_dvd_mul mul).resolve_left (by decide))
  have send : SameLine ((Pipe.port (3*C) 0 G (-1) (by decide) (by decide)).act (ray s T B))
      (ray G (s*T) L) := by
    rw [Pipe.port, ray, wire, Pipe.change_act, ray, wire]
    exact scaled (s := (1 : Int)) (by decide) (by ring) (by unfold L; ring)
  refine (t.reader.same send).thenDo (t.miss hn live r bad.2 (D := s*D) (by unfold T; ring) ?_)
  have check := dvd_add (dvd_mul_of_dvd_right stamp s) (dvd_mul_of_dvd_right hit (r*s))
  have eq := bad.1
  rw [show s*D-r*L=s*(D-d*B)+r*s*T by unfold L; linear_combination B*eq]
  exact check

theorem forced (unit : ¬P ∣ B) (stamp : P ∣ D-d*B) (mark : ¬P ∣ Q+s*d-ink)
    (safe : Shield (track s D B 0)) (bad : Blocked (s*d) r) (k : Nat) :
    t.run (track s D B k) ⤳ t.run (track s D B 0) := by
  refine (t.guess unit stamp mark safe k).thenDo ⟨?_,Or.inl⟩
  rintro m (done | ⟨j,_,lt,rest⟩)
  · exact done
  · exact False.elim ((t.blocked unit stamp bad (by omega : 0 < k+1-j)).1 m rest)

theorem pass (pos : 0 < n) (unit : ¬P ∣ B) (d r : Int)
    (p : Plain (Q+s*d)) (bad : Blocked (s*d) r)
    (eq : A = P^n*D) (stamp : P ∣ D-d*B) :
    t.run (wire Q s A B) ⤳ t.run (wire Q s (P*D) B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [eq]
  simpa only [track, Nat.zero_add, pow_one] using
    t.forced unit stamp p.1 (p.shield (track_head unit stamp)) bad k

theorem drop (pos : 0 < n) (unit : ¬P ∣ B) (d r : Int)
    (p : Plain (Q+s*d)) (bad : Blocked (s*d) r) (pin : Only (Q+s*d) [])
    (eq : A = P^n*D) (stamp : P ∣ D-d*B) : t.run (wire Q s A B) ⤳ dead :=
  (t.pass pos unit d r p bad eq stamp).thenDo (Reader.wrong
    (wire_sees _ _ unit rfl stamp) pin.1 pin.2.1)

theorem pick (pos : 0 < n) (unit : ¬P ∣ B) (d r : Int) (a : Key)
    (p : Plain (Q+s*d)) (bad : Blocked (s*d) r) (pin : Only (Q+s*d) [a])
    (low : P ∣ U) (eq : A = P^n*(d*B+U)) :
    t.run (wire Q s A B) ⤳ t.run ((a.rest t.board).act (ray s U B)) := by
  have mark : a.guard=Q+s*d := by simpa using pin.2.2
  have stamp : P ∣ d*B+U-d*B := by simpa using low
  refine (t.pass pos unit d r p bad eq stamp).thenDo
    (Reader.single (a := a) (wire_sees _ _ unit rfl stamp) pin.1 pin.2.1 ?_)
  change SameLine (((Pipe.cut a.guard).chain (a.rest t.board)).act _) _
  rw [Pipe.chain_act, mark]
  exact Pipe.congruent _ (cut_wire rfl)

end Test
end Planar.Sieve
