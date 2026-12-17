import Planar.RelayChoice

/-!
# Effective numerical budgets of the reader
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge

noncomputable section
open Classical

namespace Search

theorem exponent : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem cascade_cost (k : ℕ) : Primrec fun b => cascade b k := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih =>
    exact nat_add.comp (nat_mul.comp (const 6) ih) (nat_mul.comp (const 12) Primrec.id)

theorem reel_cost : Primrec₂ reel := by
  have step : Primrec₂ fun p : ℕ × ℕ => fun x => cascade (4*(p.1+1)*x) 37 :=
    (cascade_cost 37).comp (nat_mul.comp (nat_mul.comp (const 4)
      (nat_add.comp (fst.comp fst) (const 1))) snd)
  refine (snd.nat_iterate (const 1) step).to₂.of_eq fun t k => ?_
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,reel]

theorem ground_cost : Primrec ground :=
  (cascade_cost 37).comp (nat_mul.comp (const 4) (nat_mul.comp (const 14)
    (reel_cost.comp Primrec.id (const 5))))

theorem initial_cost : Primrec₂ initial := by
  have reelPart := nat_mul.comp (const 2) (reel_cost.comp (fst (β := ℕ)) (const 5))
  have window := nat_mul.comp (const 5) (nat_mul.comp (const 2)
    (nat_mul.comp (snd (β := ℕ)) reelPart))
  exact nat_add.comp (nat_add.comp (ground_cost.comp fst) window)
    (nat_mul.comp (const 2) (nat_mul.comp (const 48) snd))

theorem stock_cost : Primrec₂ stock :=
  nat_add.comp (nat_add.comp (nat_add.comp initial_cost (reel_cost.comp fst (const 8)))
    (nat_mul.comp (const 3) fst)) snd

theorem mass_cost (k : ℕ) : Primrec fun b => mass b k := by
  induction k with
  | zero => exact nat_add.comp Primrec.id (const 1024)
  | succ k ih =>
    exact nat_mul.comp (exponent.comp (nat_add.comp ih (const 1)) (const 2)) (const (drain 37+4))

theorem debit_cost : Primrec₂ debit :=
  nat_add.comp snd (nat_mul.comp (const 2) (reel_cost.comp fst (nat_add.comp snd (const 5))))

theorem ledger_cost (k : ℕ) : Primrec₂ fun t b => ledger t b k := by
  induction k with
  | zero => exact Primrec₂.right
  | succ k ih => exact ih.comp fst debit_cost

theorem allowance_cost : Primrec₂ allowance := by
  have common := (mass_cost 27).comp stock_cost
  have tails := nat_max.comp ((ledger_cost 11).comp fst common) ((ledger_cost 2).comp fst common)
  exact nat_max.comp snd (nat_max.comp ((ledger_cost 29).comp fst initial_cost)
    (nat_max.comp ((mass_cost 22).comp stock_cost) tails))

theorem separation_cost : Primrec₂ separation := by
  have price := allowance_cost.comp (nat_add.comp (nat_mul.comp (const 2) fst) (const 1)) snd
  exact nat_add.comp (nat_mul.comp (const 4) price)
    (nat_mul.comp (const 1000) (nat_add.comp fst (const 24)))

theorem reserve_cost : Primrec ReturnHinge.reserve :=
  nat_add.comp (nat_mul.comp (const 8)
    (exponent.comp (nat_add.comp Primrec.id (const 1)) (const 8))) (const 34)

end Search

end

end Planar.Relay
