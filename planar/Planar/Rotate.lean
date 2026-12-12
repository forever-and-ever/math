import Planar.ReturnWord

/-!
# A whole word adds one tick

All four moduli are coprime to six, so every letter is reversible
on the control register. On the three label and time dials the six
words are translations. It suffices to check their values at zero and
one, since every word acts affinely.
-/

namespace Planar.Shuttle

/-- Read the three dials of a control residue. -/
def dials (z : Nat) : Board := ⟨z%period,z%blue,z%red⟩

namespace Ratio

theorem go_small (r : Ratio) (z : Nat) : r.go z<stepSize := Nat.mod_lt _ (by decide)

theorem local_phase (r : Ratio) (z : Nat) : r.go z%pitch=r.hop (z%pitch) := by
  unfold go hop
  rw [Nat.mod_mod_of_dvd _ (by decide : pitch ∣ stepSize),Nat.add_mod _ _ pitch,
    Nat.mul_mod _ _ pitch,Nat.add_mod (r.coefficient*(z%pitch)),Nat.mul_mod r.coefficient (z%pitch),
    Nat.mod_mod]

theorem injective (r : Ratio) {x y : Nat} (h : r.go x=r.go y) :
    x ≡ y [MOD stepSize] := by
  have co : Nat.Coprime r.coefficient stepSize := by cases r <;> decide
  have eq : r.coefficient*x+r.ink ≡ r.coefficient*y+r.ink [MOD stepSize] := h
  exact Nat.ModEq.cancel_left_of_coprime co.symm (Nat.ModEq.add_right_cancel' _ eq)

end Ratio

namespace Paths

/-- Action of a word on the entire control residue. -/
def apply : Nat → List Ratio → Nat
  | z,[] => z
  | z,r::rs => apply (r.go z) rs

theorem apply_append (z : Nat) (u v : List Ratio) :
    apply z (u++v)=apply (apply z u) v := by
  induction u generalizing z with
  | nil => rfl
  | cons r u ih => exact ih (r.go z)

theorem phase (z : Nat) (w : List Ratio) :
    apply z w%pitch=pose (z%pitch) w := by
  induction w generalizing z with
  | nil => rfl
  | cons r w ih => rw [apply,ih,Ratio.local_phase,pose]

theorem injective {x y : Nat} (hx : x<stepSize) (hy : y<stepSize)
    {w : List Ratio} (h : apply x w=apply y w) : x=y := by
  induction w generalizing x y with
  | nil => exact h
  | cons r w ih =>
    have hit : r.go x=r.go y := ih (r.go_small x) (r.go_small y) h
    exact (r.injective hit).eq_of_lt_of_lt hx hy

private theorem line (z : Nat) (w : List Ratio) :
    apply z w+z*apply 0 w ≡ apply 0 w+z*apply 1 w [MOD stepSize] := by
  induction w using List.reverseRecOn with
  | nil => simp [apply]; rfl
  | append_singleton w r ih =>
    simp only [apply_append,apply]
    have go (x : Nat) : r.go x ≡ r.coefficient*x+r.ink [MOD stepSize] :=
      Nat.mod_mod _ _
    apply ((go _).add ((go _).mul_left z)).trans
    refine Nat.ModEq.trans ?_ ((go _).add ((go _).mul_left z)).symm
    convert (ih.mul_left r.coefficient).add_right (r.ink+z*r.ink) using 1 <;> ring

private def trial (s : Side) (p : Pen) :=
  let w := word s p
  decide (dials (apply 0 w)=(dials 0).tick p ∧ dials (apply 1 w)=(dials 1).tick p)

-- Compute both affine coordinates on all six words, up to 2160 letters.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem run : every trial=true := by decide +kernel

private theorem add {x y z t m a : Nat} (eq : t+z*x ≡ x+z*y [MOD m])
    (zero : x%m=a%m) (one : y%m=(1+a)%m) : t%m=(z%m+a)%m := by
  have hx : x ≡ a [MOD m] := zero
  have hy : y ≡ 1+a [MOD m] := one
  have h : t+z*a ≡ a+z*(1+a) [MOD m] :=
    ((hx.mul_left z).add_left t).symm.trans (eq.trans (hx.add (hy.mul_left z)))
  rw [show a+z*(1+a)=z+a+z*a by ring] at h
  rw [Nat.mod_add_mod]
  exact Nat.ModEq.add_right_cancel' _ h

private theorem board {x y z t : Nat} {p : Pen}
    (eq : t+z*x ≡ x+z*y [MOD stepSize])
    (result : dials x=(dials 0).tick p ∧ dials y=(dials 1).tick p) :
    dials t=(dials z).tick p := by
  have first := congrArg Board.t result.1
  have last := congrArg Board.t result.2
  unfold dials Board.tick
  rw [Board.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · exact add (a := 1) (eq.of_dvd (by decide : period ∣ stepSize)) first last
  · exact add (a := if p=.first then 1 else 0) (eq.of_dvd (by decide : blue ∣ stepSize))
      (by simpa [dials,Board.tick] using congrArg Board.i result.1) (congrArg Board.i result.2)
  · exact add (a := if p=.second then 1 else 0) (eq.of_dvd (by decide : red ∣ stepSize))
      (by simpa [dials,Board.tick] using congrArg Board.j result.1) (congrArg Board.j result.2)

theorem ticks (z : Nat) (s : Side) (p : Pen) :
    dials (apply z (word s p))=(dials z).tick p := by
  have eq := line z (word s p)
  have pass : trial s p=true := of_every (f := trial) run s p
  unfold trial at pass
  have result : dials (apply 0 (word s p))=(dials 0).tick p ∧
      dials (apply 1 (word s p))=(dials 1).tick p :=
    of_decide_eq_true pass
  exact board eq result

end Paths
end Planar.Shuttle
