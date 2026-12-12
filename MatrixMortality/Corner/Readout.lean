import MatrixMortality.Corner.Finite
import MatrixMortality.Echo.Recorder
import MatrixMortality.Echo.Parser

/-! # The digits of a variable table are primitive recursive -/

namespace MatrixMortality.Echo

/-- The denominator of the program's radix as a natural number. -/
def Beacon.denom (p : Beacon) := (8*p.b+1)*p.stride

theorem Beacon.radix (p : Beacon) :
    p.scale.r=(↑(2*p.denom+1) : ℚ)/p.denom := by
  simp only [Scale.r,Scale.p,Beacon.scale,denom]
  push_cast
  rfl

theorem Beacon.denom_pos (p : Beacon) : 0<p.denom :=
  Nat.mul_pos (Nat.succ_pos _) p.stride_pos

namespace Wired
open _root_.Primrec

variable {α : Type} [Primcodable α] {p : α → Beacon} (wire : Wired p)
include wire

theorem h : Primrec fun w => (p w).h :=
  nat_add.comp (nat_mul.comp (const 4) wire.size) (const 12)

theorem b : Primrec fun w => (p w).b :=
  nat_add.comp (nat_mul.comp (const 2) wire.h) (const 3)

theorem period : Primrec fun w => (p w).periodSize := nat_mul.comp wire.size wire.b

theorem denominator : Primrec fun w => (p w).denom :=
  nat_mul.comp (succ.comp (nat_mul.comp (const 8) wire.b))
    (nat_mul.comp (nat_sub.comp (nat_mul.comp (const 2) wire.size) (const 1)) wire.period)

private theorem clock : Primrec₂ fun w j => (p w).clock j false := by
  have row := nat_mod.comp (Primrec.snd (α := α) (β := ℕ)) (wire.size.comp fst)
  have phase : Primrec fun z : α × ℕ => z.2%2 := nat_mod.comp snd (const 2)
  have act := wire.lookup.comp fst row
  have place : Primrec fun z : α × ℕ => (p z.1).place z.2 :=
    option_getD.comp act (nat_sub.comp (const 1) phase)
  have early : Primrec fun z : α × ℕ => (p z.1).early z.2 :=
    (dom_finite Bool.toNat).comp (option_isSome.comp act)
  have code : Primrec fun z : α × ℕ => (p z.1).front z.2 :=
    ite (Primrec.eq.comp row (const 0)) (const [2,0])
      (MatrixMortality.Primrec.list_replicate.comp phase (const 0))
  have sum : Primrec fun z : α × ℕ => ((p z.1).front z.2).sum :=
    (ite (Primrec.eq.comp row (const 0)) (const 2) (const 0)).of_eq fun z => by
      simp only [Beacon.front]; split <;> simp [List.sum_replicate]
  have l := wire.b.comp (fst (β := ℕ))
  have high := wire.h.comp (fst (β := ℕ))
  have before : Primrec fun z : α × ℕ => (p z.1).before z.2 :=
    nat_sub.comp (nat_add.comp (wire.size.comp fst) place) (const 1)
  have after : Primrec fun z : α × ℕ => (p z.1).after z.2 :=
    nat_sub.comp (nat_sub.comp (wire.size.comp fst) place) (const 1)
  have pause : Primrec fun z : α × ℕ => (p z.1).pause z.2 :=
    nat_sub.comp (nat_sub.comp high (const 1))
      (nat_add.comp (succ.comp (list_length.comp code)) before)
  have pad : Primrec fun z : α × ℕ => (p z.1).pad z.2 :=
    nat_sub.comp l (succ.comp (nat_add.comp (nat_add.comp high (const 2)) after))
  have introPart : Primrec fun z : α × ℕ => (p z.1).left z.2 :=
    list_append.comp (list_append.comp (list_append.comp code
      (list_cons.comp (nat_sub.comp (succ.comp high) sum) (const [])))
      (MatrixMortality.Primrec.list_replicate.comp before l))
      (MatrixMortality.Primrec.list_replicate.comp pause (const 0))
  have spike : Primrec fun z : α × ℕ => (p z.1).focus z.2 false :=
    list_cons.comp (nat_sub.comp l early)
      (list_cons.comp (const 0) (list_cons.comp (nat_add.comp (const 0) early) (const [])))
  have outroPart : Primrec fun z : α × ℕ => (p z.1).right z.2 :=
    list_append.comp (list_append.comp (MatrixMortality.Primrec.list_replicate.comp after l)
      (list_cons.comp (nat_sub.comp (nat_sub.comp l high) (const 1)) (const [])))
      (MatrixMortality.Primrec.list_replicate.comp pad (const 0))
  exact (list_append.comp (list_append.comp introPart spike) outroPart).to₂

theorem program : Primrec₂ fun w i => (p w).program i := by
  have len := wire.b.comp (fst (β := ℕ))
  exact (list_getI.comp (wire.clock.comp fst (nat_div.comp snd len)) (nat_mod.comp snd len)).to₂

theorem digits : Primrec fun w => (List.range (p w).periodSize).map
    (fun i => (p w).program ((p w).b+i)) :=
  list_map (list_range.comp wire.period)
    (wire.program.comp fst (nat_add.comp (wire.b.comp fst) snd)).to₂

end Wired
end MatrixMortality.Echo
