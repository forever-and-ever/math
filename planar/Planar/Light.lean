import Planar.Stroke

/-!
# A guard on the control residue

At a return to the hub the dials must describe a legal position.
Four letters later they certify that the pen was permitted there.
Elsewhere the filters alone decide whether a phase is available.
-/

namespace Planar.Shuttle
open Paths

/-- Starting residue, in all four moduli at once. -/
abbrev start := 1275823574080646910695709796855
/-- The residue reserved for the target. -/
abbrev stop := 4185155280476048513830032413394

theorem start_lt : start<stepSize := by decide
theorem start_phase : start%pitch=hub := by decide
theorem start_board : dials start=.first := by decide
theorem stop_lt : stop<stepSize := by decide
theorem stop_phase : stop%pitch=hub := by decide
theorem stop_board : dials stop=.last := by decide

variable {z a b : Nat} {s : Side} {p : Pen} {g : Check}

theorem stop_unique (low : z<stepSize) (eq : z%pitch=hub) (final : dials z=.last) :
    z=stop := by
  have hit := final.trans stop_board.symm
  have one : z ≡ stop [MOD period] := congrArg Board.t hit
  have two : z ≡ stop [MOD blue] := congrArg Board.i hit
  have three : z ≡ stop [MOD red] := congrArg Board.j hit
  have joint : z ≡ stop [MOD stepSize] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime pitch (period*(blue*red)))).mp
      ⟨eq.trans stop_phase.symm,
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime period (blue*red))).mp
          ⟨one,(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime blue red)).mp
            ⟨two,three⟩⟩⟩
  exact joint.eq_of_lt_of_lt low stop_lt

/-- Residue filter and its accompanying data test. -/
def Lit (z : Nat) (g : Check) :=
  bright (z%pitch)=true ∧
  ((z%pitch=hub ∧ (dials z).Site g) ∨ (ordinary (z%pitch)=true ∧ g=.free) ∨
    (∃ s p u, u<stepSize ∧ z%pitch=notch s p ∧ z=Paths.apply u (stem s p) ∧
      (dials u).Permit s p ∧ g=.free))

theorem Lit.board (lit : Lit z g) (eq : z%pitch=hub) : (dials z).Site g := by
  rcases lit.2 with h|h|⟨s,p,_,_,x,_⟩
  · exact h.2
  · exact (quiet h.1 eq).elim
  · exact (separated s p (x.symm.trans eq)).elim

theorem Lit.permit (lit : Lit (Paths.apply z (stem s p)) g)
    (low : z<stepSize) (eq : z%pitch=hub) : (dials z).Permit s p := by
  have mark : Paths.apply z (stem s p)%pitch=notch s p := by rw [phase,eq]; rfl
  rcases lit.2 with h|h|⟨t,q,u,lt,x,hit,yes,_⟩
  · exact (separated s p (mark.symm.trans h.1)).elim
  · exact (plain h.1 mark).elim
  · obtain ⟨rfl,rfl⟩ := distinct (mark.symm.trans x)
    exact Paths.injective low lt hit ▸ yes

theorem Lit.center (eq : z%pitch=hub) (site : (dials z).Site g) : Lit z g :=
  ⟨by rw [eq]; exact home,.inl ⟨eq,site⟩⟩

theorem Lit.arm (low : z<stepSize) (eq : z%pitch=hub) (yes : (dials z).Permit s p) :
    Lit (Paths.apply z (stem s p)) .free := by
  have mark : Paths.apply z (stem s p)%pitch=notch s p := by rw [phase,eq]; rfl
  have bright_end {x w} (ok : clear x w=true) (ne : w≠[]) : bright (pose x w)=true := by
    induction w generalizing x with
    | nil => contradiction
    | cons r w ih =>
      rw [clear,Bool.and_eq_true] at ok
      cases w with
      | nil => exact ok.1
      | cons => exact ih ok.2 (by simp)
  refine ⟨?_,.inr (.inr ⟨_,_,z,low,mark,rfl,yes,rfl⟩)⟩
  rw [mark]
  exact bright_end (body s p).1 (by cases s <;> cases p <;> decide)

/-- A right-hand test uses the stronger congruence 2^a·3^b = 1 mod 3. -/
def Check.Takes : Check → Nat → Nat → Prop
  | .free,_,_ => True
  | .left,a,_ => a=0
  | .right,a,b => b=0 ∧ 2 ∣ a

theorem Check.lift (h : g.Holds a b) : g.Takes (unit*a) (unit*b) := by
  cases g <;> simp only [Holds,Takes,unit] at h ⊢ <;> first | trivial | omega

theorem Check.lower (h : g.Holds (unit*a) (unit*b)) : g.Holds a b := by
  cases g <;> simp [Holds,unit] at h ⊢ <;> assumption

end Planar.Shuttle
