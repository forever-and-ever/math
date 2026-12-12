import MatrixMortality.Corner.Plant
import MatrixMortality.Computability

/-! # Effective installation of a finite program in a variable firing table -/

namespace MatrixMortality.Echo

/-- A family of tables with primitive-recursive period and indexed lookup. -/
structure Wired {α : Type} [Primcodable α] (p : α → Beacon) : Prop where
  size : Primrec (fun w => (p w).period)
  lookup : Primrec₂ (fun w i => (p w).fire i)

namespace Plate
open _root_.Primrec

private theorem color_rec : Primrec color := by
  have count : Primrec (fun v : List Bool => v.count true) := by
    have inc : Primrec (fun t : Bool × ℕ => t.2 + if t.1 == true then 1 else 0) :=
      nat_add.comp snd ((dom_finite (fun x : Bool => if x == true then 1 else 0)).comp fst)
    exact (list_rec Primrec.id (const 0)
      ((inc.comp ((fst.comp snd).pair (snd.comp (snd.comp snd)))).to₂)).of_eq fun v => by
        induction v with
        | nil => rfl
        | cons x v ih => rw [List.count_cons]; exact congrArg (· + _) ih
  exact nat_mod.comp (count.comp MatrixMortality.Primrec.nat_bits) (const 2)

variable {α : Type} (p : Plate α) (t : Beat α)

private theorem capacity_rec : Primrec p.capacity :=
  nat_mul.comp (const p.span) (succ.comp list_length)

private theorem index_rec : Primrec p.index := by
  have slot : Primrec (fun i : ℕ => i/p.span) := nat_div.comp Primrec.id (const p.span)
  exact nat_add.comp (nat_mul.comp (const 2) slot)
    (nat_sub.comp (nat_mod.comp Primrec.id (const p.span)) (color_rec.comp slot))

private theorem child_rec : Primrec₂ p.child :=
  (ite (nat_lt.comp snd (list_length.comp fst))
    (nat_add.comp (nat_mul.comp (const p.span) snd) (color_rec.comp snd))
    (nat_add.comp (list_getI.comp fst (nat_sub.comp snd (list_length.comp fst)))
      (nat_mul.comp (const 7) (color_rec.comp snd)))).to₂

private theorem firstChild_rec : Primrec₂ p.firstChild :=
  (nat_add.comp (nat_mul.comp (const 2)
    (nat_div.comp (p.child_rec.comp fst (p.index_rec.comp snd)) (const 2)))
    (nat_mod.comp snd (const 2))).to₂

private theorem rewind_rec {β : Type} [Primcodable β] {m k v : β → ℕ}
    (a : Primrec m) (b : Primrec k) (c : Primrec v) :
    Primrec fun x => rewind (m x) (k x) (v x) :=
  nat_mod.comp (nat_sub.comp (nat_add.comp a c)
    (nat_mod.comp (succ.comp (nat_mul.comp (const 2) b)) a)) a

private theorem route_rec : Primrec (fun i => p.route t 1 (p.low i)) := by
  let table := List.ofFn (fun i : Fin p.span => p.route t 1 i)
  have access := list_getI.comp (const table) (nat_mod.comp Primrec.id (const p.span))
  refine access.of_eq fun i => ?_
  have fit : i%p.span<table.length := by simpa [table] using Nat.mod_lt i p.span_pos
  rw [List.getI,id_eq,List.getD_eq_getElem _ _ fit]
  simp [table,low]

theorem wired : Wired (p.plant t) := by
  have length : Primrec delay :=
    nat_sub.comp (nat_mul.comp (const 2) list_length) (const 1)
  have stamped : Primrec₂ (fun z : List ℕ × ℕ => rewind p.span (delay z.1)) :=
    (rewind_rec (const p.span) (length.comp (fst.comp fst)) snd).to₂
  refine ⟨p.capacity_rec,Primrec₂.mk ?_⟩
  exact ite (Primrec.eq.comp snd (const 0)) (const (some 1))
    (ite (nat_lt.comp (nat_mod.comp snd (const p.span)) (const 3))
      (option_some.comp (rewind_rec (p.capacity_rec.comp fst)
        (nat_sub.comp (p.index_rec.comp snd) (const 1)) (p.firstChild_rec.comp fst snd)))
      (option_map ((p.route_rec t).comp snd) stamped))

end Plate
end MatrixMortality.Echo
