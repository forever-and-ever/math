import Planar.RelayPanel

/-!
# Bounds independent of the number of sockets

The real contraction pays for another signed digit at every step.
Four ones following a field suffice to shield its guard. A fifth
absorbs the cost of undoing a write when preparing an alternative
branch. No bound here depends on how long the frame is.
-/

namespace Planar.Relay
open MatrixMortality ReturnHinge

/-- Additional space in the physical account used by the frame builder. -/
structure Room (m : Rig) : Prop where
  minimum : 4 ≤ m.radius
  spare : Deferred m.place (m.radius/2) 4 m.ink

/-- A digit leaves room for the cost of its tail. -/
def Fits (m : Rig) (d : ℤ) := 4*d.natAbs ≤ m.radius

variable {m : Rig} {x y : Beam} {d : ℤ} {ds : List ℤ}

theorem Fits.cap (h : Fits m d) : d.natAbs ≤ m.radius := by
  unfold Fits at h
  omega

theorem Room.bit (space : Room m) (h : d = 0 ∨ d = 1) : Fits m d := by
  rcases h with rfl|rfl
  · simp [Fits]
  · exact space.minimum

theorem Room.fade (m : Rig) : Meter m.place (1/4) m.r := by
  have cap := (Meter.scale (s := m.place) m.tick.scale 6).size
  have h := Cap.mul cap m.tick.small
  refine ⟨m.place.ring.pow_mem m.place.small 7,?_⟩
  rw [Rig.r,pow_succ]
  exact h.relax (by norm_num)

namespace Beam

theorem ext_eval (eq : ∀ u, x.eval u = y.eval u) : x = y := by
  have cost := eq 0
  have slope := eq 1
  simp only [eval,mul_zero,add_zero] at cost
  simp only [eval,cost,mul_one,add_right_inj] at slope
  cases x
  cases y
  exact congrArg₂ Beam.mk cost slope

theorem prepend_append (m : Rig) (ds es : List ℤ) (x : Beam) :
    prepend m (ds++es) x = prepend m ds (prepend m es x) := by
  exact ext_eval fun u => by simp only [prepend_eval,pack_append]

theorem prepend_nil (m : Rig) (x : Beam) : prepend m [] x = x :=
  ext_eval fun u => by rw [prepend_eval,pack]

theorem prepend_injective (m : Rig) (ds : List ℤ) : Function.Injective (prepend m ds) := by
  intro x y eq
  refine ext_eval fun u => ?_
  have h := congrArg (fun b => b.eval u) eq
  simp only [prepend_eval] at h
  clear eq
  induction ds with
  | nil => exact h
  | cons d ds ih =>
    rw [pack,pack] at h
    exact ih (mul_left_cancel₀ m.r_ne (add_left_cancel h))

theorem add_injective (b : ℚ) : Function.Injective (fun x : Beam => x.add b) := by
  intro x y eq
  refine ext_eval fun u => ?_
  have h := congrArg (fun a => a.eval u) eq
  simp only [add_eval] at h
  exact add_right_cancel h

theorem add_inverse (x : Beam) (b : ℚ) : (x.add (-b)).add b = x := by
  exact ext_eval fun u => by simp only [add_eval,neg_add_cancel_right]

theorem Paid.extend (p : Paid m x) (hd : Fits m d) :
    Meter m.place (m.radius/2) (prepend m [d] x).bias ∧
    Meter m.place (m.radius/1000000) (prepend m [d] x).rate := by
  have cap : Meter m.place (m.radius/4) d := by
    refine ⟨m.place.cast _,?_⟩
    have tall : (4 : ℚ)*↑d.natAbs ≤ m.radius := by exact_mod_cast hd
    rw [Int.cast_abs.symm]
    have id : (↑d.natAbs : ℚ) = ↑|d| := by simp
    linarith
  constructor
  · exact (cap.add ((Room.fade m).mul p.constant)).relax (by linarith)
  · simp only [prepend,List.length_cons,List.length_nil,zero_add,pow_one]
    exact p.variablePart.damp ((Room.fade m).relax (by norm_num))

theorem Paid.digit (p : Paid m x) (hd : Fits m d) : Paid m (prepend m [d] x) :=
  ⟨(p.extend hd).1.relax (by linarith [(Nat.cast_nonneg m.radius : (0:ℚ) ≤ m.radius)]),
    (p.extend hd).2⟩

theorem Paid.stack (p : Paid m x) (h : ∀ d ∈ ds, Fits m d) : Paid m (prepend m ds x) := by
  induction ds with
  | nil => rwa [prepend_nil]
  | cons d ds ih =>
    rw [← List.singleton_append,prepend_append]
    exact (ih (fun _ t => h _ (List.mem_cons_of_mem _ t))).digit (h _ List.mem_cons_self)

theorem Paid.ones (p : Paid m x) (space : Room m) (k : ℕ) :
    Paid m (prepend m (List.replicate k 1) x) :=
  p.stack fun _ h => space.bit (.inr (List.eq_of_mem_replicate h))

end Beam
end Planar.Relay
