import Planar.RelayDrift

/-!
# Decoding the source from an unwanted position

The negative ordinary offsets recover the intended source. A
negative pin offset distinguishes the remaining mixed cases.
If a primary symbol has cancelled, the positive offset at its mate
still distinguishes the auxiliary pair.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

namespace Drift

variable {g : Scale} {target : ℕ} {a b : Drift g target} {s w : Slot g target}
  {x y : Tap} {z v : Site g target}

private theorem pin (d : Drift g target) :
    d.code none < 0 ↔ match d with
      | .high _ => True
      | .cross _ z _ => z ≠ none
      | _ => False := by
  cases d with
  | main | high => simp [code,unitAt]
  | shot | recoil => simp [code,unitAt]; split <;> omega
  | cross _ u =>
    cases u <;> simp [code,unitAt]

private theorem owing (same : a.code = b.code) (s : Slot g target) : a.debt s ↔ b.debt s := by
  rw [← negative,← negative,same]

private theorem basic (same : a.code = b.code) (h : ∀ v, ¬a.debt v) : a = b := by
  have other (v : Slot g target) : ¬b.debt v := mt (owing same v).mpr (h v)
  have pinEq := (pin a).symm.trans ((iff_of_eq (congrArg (· < (0:ℤ))
    (congrFun same none))).trans (pin b))
  have casesOf (d : Drift g target) (no : ∀ v, ¬d.debt v) :
      d = .main ∨ ∃ s, d = .high s := by
    cases d with
    | main => exact .inl rfl
    | high s => exact .inr ⟨s,rfl⟩
    | cross s _ _ => exact (no s rfl).elim
    | shot x _ _ _ => exact (no (barrel x) rfl).elim
    | recoil x _ _ => exact (no (brace x) (.inl rfl)).elim
  rcases casesOf a h with rfl|⟨i,rfl⟩ <;> rcases casesOf b other with rfl|⟨j,rfl⟩
  · rfl
  · exact (pinEq.mpr trivial).elim
  · exact (pinEq.mp trivial).elim
  · have eq := Option.some.inj (unitAt_injective (sub_left_inj.mp same))
    rw [eq]

private theorem cross_unique {hs : z ≠ some s} {hw : v ≠ some w}
    (same : (cross s z hs).code = (cross w v hw).code) :
    cross s z hs = cross w v hw := by
  have eq : s = w := (owing same s).mp rfl
  subst w
  rw [code,code,sub_left_inj,add_left_inj,sub_left_inj] at same
  exact (unitAt_injective same) ▸ rfl

private theorem pin_source {hs : z ≠ some s} (same : (cross s z hs).code = b.code)
    (nonnegative : ¬b.code none < 0) : z = none := by
  by_contra ne
  have pos : (cross s z hs).code none < 0 := (pin _).mpr ne
  exact nonnegative (same ▸ pos)

private theorem cross_shot {hs : z ≠ some s} {other : v ≠ some (barrel x)}
    {free : v ≠ some (mate (barrel x))}
    (same : (cross s z hs).code = (shot x v other free).code) : False := by
  have eq : s = barrel x := (owing same s).mp rfl
  have off := pin_source same (fun h => (pin _).mp h)
  subst s z
  rw [code,code,sub_self,zero_add,sub_left_inj] at same
  exact free (unitAt_injective same.symm)

private theorem cross_recoil {hs : z ≠ some s} {other : v ≠ some (brace x)}
    (same : (cross s z hs).code = (recoil x v other).code) : False := by
  have eq : brace x = s := (owing same (brace x)).mpr (.inl rfl)
  have off := pin_source same (fun h => (pin _).mp h)
  subst s z
  have self : v = some (barrel x) := by
    by_contra ne
    have bad : (barrel x : Slot g target) = brace x := (owing same (barrel x)).mpr (.inr ⟨rfl,ne⟩)
    exact brace_ne x x bad.symm
  subst v
  rw [code,code,sub_self,zero_add] at same
  have eq : unitAt (some (mate (brace x : Slot g target))) =
      unitAt (some (mate (barrel x))) := by
    exact sub_left_inj.mp (same.trans (by abel))
  exact brace_ne x x (mates (Option.some.inj (unitAt_injective eq)))

private theorem shot_recoil {hs : z ≠ some (barrel x)}
    {free : z ≠ some (mate (barrel x))} {other : v ≠ some (brace y)}
    (same : (shot x z hs free).code = (recoil y v other).code) : False :=
  brace_ne y x ((owing same (brace y)).mpr (.inl rfl))

theorem injective : Function.Injective (code (g := g) (target := target)) := by
  intro a b same
  cases a with
  | main | high => exact basic same (fun _ => id)
  | cross s z hs =>
    cases b with
    | main | high => exact (basic same.symm (fun _ => id)).symm
    | cross => exact cross_unique same
    | shot => exact (cross_shot same).elim
    | recoil => exact (cross_recoil same).elim
  | shot x z _ _ =>
    cases b with
    | main | high => exact (basic same.symm (fun _ => id)).symm
    | cross => exact (cross_shot same.symm).elim
    | recoil => exact (shot_recoil same).elim
    | shot y w _ _ =>
      have eq : (barrel x : Slot g target) = barrel y := (owing same (barrel x)).mp rfl
      have one := barrel_injective g target eq
      subst y
      rw [code,code,sub_left_inj] at same
      cases unitAt_injective same
      rfl
  | recoil x z _ =>
    cases b with
    | main | high => exact (basic same.symm (fun _ => id)).symm
    | cross => exact (cross_recoil same.symm).elim
    | shot => exact (shot_recoil same.symm).elim
    | recoil y w _ =>
      have eq : (brace x : Slot g target) = brace y :=
        ((owing same (brace x)).mp (.inl rfl)).resolve_right fun h => brace_ne x y h.1
      have one := brace_injective g target eq
      subst y
      rw [code,code,sub_left_inj,add_left_inj,sub_left_inj] at same
      cases unitAt_injective same
      rfl

end Drift
end

end Planar.Relay
