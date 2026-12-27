import MatrixMortality.CheapBlocks

/-!
# Two bounds for an affine excursion

H-D needs outside help only on leaving D = 0. The other score
H+E-cD needs help only on landing at E = 0. At the first boundary
use the height ceiling obtained by buying blocks. At the second
use the forward guard. Neither score has to pay both bills.
-/

namespace MatrixMortality.CrossCharge

open Relation ReversePeaks

variable {r s L K T t c M : ℝ} {x y : Point}

private def bank (r L K c M : ℝ) (x : Point) : Prop :=
  x.height - x.d ≤ M ∧
    (L-r)*(x.height+x.e-c*x.d) ≤ (L-c*r)*M+(1-c)*K

private theorem empty (gap : r < L) (rp : 0 ≤ r) (cp : c ≤ 1) (mp : 0 ≤ M)
    (guard : Guard r L K y) (first : y.height - y.d ≤ M) (zero : y.e = 0) :
    (L-r)*(y.height+y.e-c*y.d) ≤ (L-c*r)*M+(1-c)*K := by
  have size := max_le (show y.height ≤ M+y.d by linarith only [first]) (add_nonneg mp y.dpos)
  have paid : L*y.d ≤ K + r*(M+y.d) :=
    le_trans guard (add_le_add_right (mul_le_mul_of_nonneg_left size rp) K)
  rw [zero]
  have low : 0 ≤ 1-c := sub_nonneg.mpr cp
  have debt : (1-c)*(L*y.d) ≤ (1-c)*(K+r*(M+y.d)) :=
    mul_le_mul_of_nonneg_left paid low
  linarith only [debt, mul_le_mul_of_nonneg_left first (sub_nonneg.mpr gap.le)]

private theorem carry (rp : 0 ≤ r) (tp : 0 ≤ t) (low : 0 ≤ c) (high : c ≤ 1)
    (gap : r < L) (cost : s+c*r ≤ L) (mp : 0 ≤ M)
    (limit : (L-r)*(T+1+t)+t*(1-c)*K ≤ (L-r-t*(1-c)*r)*M)
    (move : Step r s L x y) (guard : Guard r L K y)
    (cap : x.d = 0 → x.height ≤ T+t*x.e) (old : bank r L K c M x) :
    bank r L K c M y := by
  have pos := sub_pos.mpr gap
  have first : y.height-y.d ≤ M := by
    cases move with
    | fall h d _ => linarith only [h, le_max_left y.height 0, d, old.1, gap]
    | rise h d _ =>
      rcases x.dpos.eq_or_lt with bare | live
      · have hold := old.2
        rw [← bare, mul_zero, sub_zero] at hold
        have top : (L-r)*(x.height+1) ≤ (L-r)*M := by
          refine le_of_mul_le_mul_left ?_ (add_pos_of_pos_of_nonneg one_pos tp)
          linarith only [mul_le_mul_of_nonneg_left hold tp, limit,
            mul_le_mul_of_nonneg_left (cap bare.symm) pos.le]
        linarith only [h, y.dpos, le_of_mul_le_mul_left top pos]
      · linarith only [h, d live, old.1]
  refine ⟨first, ?_⟩
  have keep (fall : y.height+y.e-c*y.d ≤ x.height+x.e-c*x.d) :=
    le_trans (mul_le_mul_of_nonneg_left fall pos.le) old.2
  cases move with
  | fall h d e =>
    exact keep (by linarith only [cost, h, le_max_left y.height 0, e,
      mul_le_mul_of_nonneg_left d low])
  | rise h d e =>
    rcases le_total x.e 1 with paid | full
    · have zero := e.trans (max_le (sub_nonpos.mpr paid) le_rfl)
      exact empty gap rp high mp guard first (le_antisymm zero y.epos)
    · have depth : x.d ≤ y.d := by
        rcases x.dpos.eq_or_lt with bare | live
        · exact bare ▸ y.dpos
        · linarith only [d live]
      have spent := e.trans (max_le le_rfl (sub_nonneg.mpr full))
      exact keep (by linarith only [spent, h, mul_le_mul_of_nonneg_left depth low])

/-- A linear height ceiling where D vanishes bounds the entire
backwards search. Only the fraction 1-c of its price occurs in
the strict rate test. -/
theorem bounded (rp : 0 ≤ r) (sp : 0 ≤ s) (kp : 0 ≤ K) (tp : 0 ≤ t)
    (low : 0 ≤ c) (high : c ≤ 1) (cost : s+c*r ≤ L)
    (rate : t*(1-c)*r < L-r) (T : ℝ) (z : Point) :
    ∃ B : ℝ, ∀ y, ReflTransGen (fun x y => Step r s L x y ∧ Guard r L K y ∧
      (x.d = 0 → x.height ≤ T+t*x.e)) z y → y.height ≤ B ∧ y.d ≤ B ∧ y.e ≤ B := by
  have slack := sub_nonneg.mpr high
  have gap := (mul_nonneg (mul_nonneg tp slack) rp).trans_lt rate
  have small : c*r ≤ r := mul_le_of_le_one_left rp high
  let M := max (max 0 (z.height+z.e)) (((L-r)*(T+1+t)+t*(1-c)*K)/(L-r-t*(1-c)*r))
  have mp : 0 ≤ M := le_max_of_le_left (le_max_left _ _)
  have start : z.height+z.e ≤ M := le_max_of_le_left (le_max_right _ _)
  have limit : (L-r)*(T+1+t)+t*(1-c)*K ≤ (L-r-t*(1-c)*r)*M :=
    (div_le_iff₀' (sub_pos.mpr rate)).mp (le_max_right _ _)
  let C := ((L-c*r)*M+(1-c)*K)/(L-r)
  have reserve : M ≤ C :=
    (le_div_iff₀ gap).mpr (by
      linarith only [mul_le_mul_of_nonneg_right small mp, mul_nonneg slack kp])
  have initial : bank r L K c M z := by
    have score : z.height+z.e-c*z.d ≤ M := by
      linarith only [mul_nonneg low z.dpos, start]
    refine ⟨by linarith only [z.dpos, z.epos, start], ?_⟩
    exact (le_div_iff₀' gap).mp (score.trans reserve)
  obtain ⟨B, bound⟩ := ReversePeaks.bounded (K := K) rp sp low
    (small.trans_lt (sub_pos.mp gap)) (by linarith only [cost, mul_nonneg low rp])
    (mp.trans reserve) z
  refine ⟨B, fun y path => bound y ?_⟩
  suffices stronger : bank r L K c M y ∧
      ReflTransGen (fun a b => Step r s L a b ∧ Guard r L K b ∧ score c b ≤ C) z y from
    stronger.2
  induction path with
  | refl => exact ⟨initial, .refl⟩
  | @tail a b _ edge ih =>
    have next := carry rp tp low high (sub_pos.mp gap) cost mp limit
      edge.1 edge.2.1 edge.2.2 ih.1
    have cut : score c b ≤ C := by
      have funds := (le_div_iff₀' gap).mpr next.2
      unfold score
      linarith only [funds, mul_le_of_le_one_left b.epos high]
    exact ⟨next, .tail ih.2 ⟨edge.1, edge.2.1, cut⟩⟩

/-- Offset of a binary address modulo 81. The slope 9/16
is represented by 36 at both precisions used below. -/
def offset : List ℕ → ℕ
  | [] => 0
  | h :: rest => 36^h + 2*offset rest

/-- The next translation cannot lie more than one level below
its predecessor. -/
def walk : List ℕ → Bool
  | [] | [_] => true
  | h :: i :: rest => decide (h ≤ i+1) && walk (i :: rest)

private def short : List (List ℕ) :=
  [[], [0], [1,0], [0,0], [1,1,0], [0,1,0], [1,0,0], [0,0,0]]

private def deep : List (List ℕ) :=
  [[0,0,2,1,1,0], [1,1,1,0], [1,2,1,0], [0,1,1,1,0], [0,2,1,1,0],
   [0,1,2,1,0], [2,1,1,0], [2,2,1,0], [2,2,1,0,1]]

private def choose (n : ℕ) : ℕ × List ℕ :=
  if n % 9 < 8 then (1, short[n%9]?.getD []) else (2, deep[n/9]?.getD [])

/-- Every input at 9/16 has an address of excess one or two
and at most three translations per unit of excess. -/
theorem nine (i : Fin 81) :
    ∃ (k : ℕ) (w : List ℕ), (k = 1 ∨ k = 2) ∧ w.length ≤ 3*k ∧
      w.all (· ≤ k) = true ∧ walk w = true ∧ offset w % 9^k = i.val % 9^k := by
  have check : ∀ j : Fin 81,
      let k := (choose j.val).1
      let w := (choose j.val).2
      (k = 1 ∨ k = 2) ∧ w.length ≤ 3*k ∧ w.all (· ≤ k) = true ∧ walk w = true ∧
        offset w % 9^k = j.val % 9^k := by decide +kernel
  exact ⟨_, _, check i⟩

/-- The prices for 9/16 with L = 1+R. Compare the sixth and fifth
powers of 16/9 to obtain the two strict bounds on R. -/
theorem ninePrice {R k v : ℝ} (lo : 6/5 < R) (hi : R < 5/4) (excess : 0 < k)
    (budget : v ≤ 3*k) :
    5/4+19/20 ≤ 1+R ∧ 11*(1-19/20) < R ∧
      R*v-k < 11*(k-v/4) := by
  have pos : 0 < R := by linarith only [lo]
  refine ⟨by linarith only [lo], by linarith only [lo], ?_⟩
  linarith only [mul_le_mul_of_nonneg_left budget pos.le, budget,
    mul_lt_mul_of_pos_right hi excess]

end MatrixMortality.CrossCharge
