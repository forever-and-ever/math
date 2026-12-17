import Planar.RelaySpray

/-!
# On-target and displaced private deliveries
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

theorem sum_indexes {α : Type} (l : List α) (f : α → ℤ) :
    (∑ i, f (l.get i)) = (l.map f).sum := by
  calc
    _ = ((List.ofFn l.get).map f).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
    _ = _ := by rw [List.ofFn_get]

namespace Jet

theorem plain {s z : Site g target} : aimAt s z = .plain ↔ z = s := by
  rw [aimAt]
  split
  · next eq => simp [eq]
  · next ne => simp [ne]

theorem miss {s z w v : Site g target} {h : v ≠ w} :
    aimAt s z = .miss w v h ↔ s = w ∧ z = v := by
  rw [aimAt]
  split
  · next eq =>
    exact iff_of_false (by simp) (fun ⟨a,b⟩ => h (b.symm.trans (eq.trans a)))
  · simp

end Jet

namespace Trial

theorem distinct_inputs (f : Field g target) :
    Function.Injective (fun k => ((Feed.input ⟨f,k⟩).site)) := by
  intro i j eq
  have same := List.nodup_iff_injective_get.mp (unique f.val.1)
  let castIt : Fin f.val.1.inputs.length → Fin (f.val.1.inputs.map Spur.site).length :=
    fun a => ⟨a.val,by simp⟩
  have get : (f.val.1.inputs.map Spur.site).get (castIt i) =
      (f.val.1.inputs.map Spur.site).get (castIt j) := by
    simp only [List.get_eq_getElem,List.getElem_map,castIt]
    exact eq
  have val := congrArg Fin.val (same get)
  exact Fin.ext val

end Trial

namespace Grid

variable (x : Grid g target)

theorem splash_test (f : Trial.Field g target) (d : Skew g target) (i t : ℤ) :
    x.splash (.test f d) i t =
      ∑ k, x.dropAt (.inr (.inr (.inr ⟨f,k⟩))) (.test f d) i t := by
  rw [splash_eq]
  have field : (∑ e : Trial.Field g target, ∑ k,
      x.dropAt (.inr (.inr (.inr ⟨e,k⟩))) (.test f d) i t) =
      ∑ k, x.dropAt (.inr (.inr (.inr ⟨f,k⟩))) (.test f d) i t :=
    Fintype.sum_eq_single f (fun e ne => by simp [dropAt,Jet.dest,ne])
  rw [field]
  simp [dropAt,Jet.dest]

theorem test_plain (f : Trial.Field g target) (i t : ℤ) :
    x.splash (.test f .plain) i t = Spur.load f.val.1.inputs x i t := by
  rw [splash_test,Spur.load,← sum_indexes]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [dropAt,Jet.dest,Jet.plain,Jet.sign,Jet.column,Jet.delay,Spur.term,Feed.input]

theorem test_miss (f : Trial.Field g target) (s z : Site g target) (h : z ≠ s) (i t : ℤ) :
    x.splash (.test f (.miss s z h)) i t =
      ∑ k, let e := (Feed.input ⟨f,k⟩)
           if e.site = s then e.sign * x z (i-e.column) (t-e.delay) else 0 := by
  rw [splash_test]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases matchSite : (Feed.input ⟨f,k⟩).site = s <;>
    simp [dropAt,Jet.dest,Jet.miss,Jet.sign,Jet.column,Jet.delay,matchSite]

end Grid

end

end Planar.Relay
