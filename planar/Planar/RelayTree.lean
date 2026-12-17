import Planar.RelayRanks

/-!
# Flattening every panel to finite evidence
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

variable {m : Rig} {leave gate : Beam → Prop} {x : Beam} {strict : Bool}

theorem empty_book (m : Rig) (leave gate : Beam → Prop) : Closed m leave gate [] :=
  fun _ mem => (List.not_mem_nil mem).elim

theorem Derived.prior (h : Derived m leave gate false x) :
    ∃ l n, Closed m leave gate l ∧ Prior leave l n x := by
  obtain ⟨l,valid,⟨_,pause⟩|⟨e,mem,eq⟩⟩ := h
  · exact ⟨l,0,valid,.inl pause⟩
  · exact ⟨l,e.1+1,valid,.inr ⟨e,mem,Nat.lt_succ_self _,eq⟩⟩

theorem pending {P : Prop} (h : P → Derived m leave gate false x) :
    ∃ l n, Closed m leave gate l ∧ (P → Prior leave l n x) := by
  by_cases paid : P
  · obtain ⟨l,n,valid,seen⟩ := (h paid).prior
    exact ⟨l,n,valid,fun _ => seen⟩
  · exact ⟨[],0,empty_book m leave gate,fun ok => (paid ok).elim⟩

theorem derive (h : Panel m leave gate strict x) :
    Derived m leave gate strict x := by
  induction h with
  | stop pause => exact ⟨[],empty_book m leave gate,.inl ⟨rfl,pause⟩⟩
  | ones back _ ih =>
    obtain ⟨_,_,valid,seen⟩ := ih.prior
    exact valid.establish (.inl ⟨_,_,rfl,back,seen⟩)
  | field cap back _ ih =>
    obtain ⟨_,_,valid,seen⟩ := pending ih
    exact valid.establish (.inr (.inl ⟨_,_,rfl,cap,back,seen⟩))
  | pair bits back _ ih =>
    obtain ⟨_,_,valid,seen⟩ := ih.prior
    exact valid.establish (.inr (.inr (.inl ⟨_,_,_,rfl,bits,back,seen⟩)))
  | choose back _ _ dark fire =>
    obtain ⟨l,i,valid,d⟩ := dark.prior
    obtain ⟨r,j,closed,f⟩ := fire.prior
    have both := valid.append closed
    have off := d.weaken (List.subset_append_left l r) (le_max_left i j)
    have on := f.weaken (List.subset_append_right l r) (le_max_right i j)
    exact both.establish (.inr (.inr (.inr (.inl ⟨_,rfl,back,off,on⟩))))
  | start cap back _ ih =>
    obtain ⟨_,_,valid,seen⟩ := pending ih
    exact valid.establish (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,cap,back,seen⟩)))))
  | frame cap back _ ih =>
    obtain ⟨_,_,valid,seen⟩ := pending ih
    exact valid.establish (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,_,rfl,cap,back,seen⟩))))))
  | endAt cap back eq here =>
    exact (empty_book m leave gate).establish (n := 0)
      (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,_,_,rfl,cap,back,eq,here⟩))))))

theorem panel_iff : Panel m leave gate strict x ↔ Derived m leave gate strict x :=
  ⟨derive,Derived.sound⟩

end Search

end

end Planar.Relay
