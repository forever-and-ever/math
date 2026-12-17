import Planar.RelaySoffit

/-!
# A one marker terminates every affordable gate
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open Beam

theorem sink_write (m : Rig) (d : ℤ) (x : Beam) :
    (prepend m (hollow d) (undo m true x)).add m.dial.mask = prepend m (filled (d+1)) x := by
  obtain ⟨_,_,_,_,_,_,ink,_⟩ := m.account
  refine ext_eval fun u => ?_
  have eq := ink.fill d (x.eval u-m.ink)
  rw [sub_add_cancel] at eq
  rw [add_eval,prepend_eval,prepend_eval,undo,if_pos rfl,add_eval,← sub_eq_add_neg]
  exact eq

namespace Beam.Paid

theorem half {m : Rig} {x : Beam} {ds : List ℤ} (p : Paid m x)
    (ne : ds ≠ []) (h : ∀ d ∈ ds, Fits m d) :
    Meter m.place (m.radius/2) (prepend m ds x).bias := by
  obtain ⟨d,t,rfl⟩ := List.exists_cons_of_ne_nil ne
  rw [← List.singleton_append,prepend_append]
  exact ((p.stack (fun _ mem => h _ (List.mem_cons_of_mem _ mem))).extend (h _ List.mem_cons_self)).1

end Beam.Paid

namespace Drawing.Built

variable {c : Angles g target} {m : Rig} (h : c.drawing.Built c.allowance m)
include h

theorem threshold_shape {z : Beam} (fare : Farewell m z) :
    ∃ (d : ℤ) (x : Beam), Fits m d ∧ Paid m x ∧ SafeBack m x ∧
      (prepend m (hollow d) x).add m.dial.mask = sink m z ∧
        threshold m z = prepend m (1::hollow d) x := by
  obtain ⟨d,y,size,pay,line⟩ := h.emerge fare
  have same := (sink_write m d (spacer m 0 y)).trans line.symm
  refine ⟨d,_,size,pay.padded h.ready 0 true,pay.shelter h.ready 0 true,same,?_⟩
  rw [threshold,show 1::hollow d = [1]++hollow d from rfl,prepend_append]
  exact congrArg _ (add_injective _ ((sink m z).add_inverse _ |>.trans same.symm))

theorem threshold_half {z : Beam} (fare : Farewell m z) :
    Meter m.place (m.radius/2) (threshold m z).bias := by
  obtain ⟨d,x,size,pay,_,_,line⟩ := h.threshold_shape fare
  rw [line]
  have one := h.ready.bit (d := 1) (.inr rfl)
  have zero := h.ready.bit (d := 0) (.inl rfl)
  have neg : Fits m (-1) := h.ready.minimum
  exact pay.half (by simp) (by simp [hollow,zero,one,neg,size])

theorem sealed_gate {z : Beam} {leave gate : Beam → Prop} {l : ℕ}
    (fare : Farewell m z) (here : gate z) : Shield m leave gate l (threshold m z) := by
  obtain ⟨d,x,size,pay,back,balance,line⟩ := h.threshold_shape fare
  rw [line]
  refine ⟨.endAt size.cap back balance here,fun _ => ?_⟩
  have one := h.ready.bit (d := 1) (.inr rfl)
  have neg : Fits m (-1) := h.ready.minimum
  let t := List.replicate 17 (-1 : ℤ) ++ [1]
  have fund := pay.stack (ds := t) (by simp [t,neg,one])
  refine ⟨1,d,0,-1,_,by decide,one.cap,size.cap,by simp,neg.cap,?_,fund,?_⟩
  · simp [Safe]
  · rw [← prepend_append]
    rfl

end Drawing.Built

end

end Planar.Relay
