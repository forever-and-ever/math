import Planar.RelaySing

/-! # Finite clock for the fixed pulse score -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

variable {g : Scale} {k j : Nat} {s t : Cursor} {d : Int}

/-- The descending count at the front of a register test is bounded. -/
def Within : Cursor → Prop
  | .negative n => n ≤ 100
  | .positive n => n < 100
  | _ => True

/-- A control position without its gap counter. -/
abbrev Seat := {s : Cursor // Within s}

private def index (a : Seat) : Mode × Fin 101 :=
  let n (i : Nat) : Fin 101 := ⟨min i 100, by omega⟩
  match a.val with
  | .negative i => (.entry, n i)
  | .positive i => (.plus, n i)
  | .band s => (.cycle s, 0)
  | .home => (.home, 0)
  | .rise => (.rise, 0)
  | .confirm => (.minus, 0)
  | .arm l => (.arm l, 0)
  | .refund => (.invoice, 0)
  | .settle => (.aim, 0)

private def recover : Mode × Fin 101 → Cursor
  | (.entry, i) => .negative i.val
  | (.plus, i) => .positive i.val
  | (.cycle s, _) => .band s
  | (.home, _) => .home
  | (.rise, _) => .rise
  | (.minus, _) => .confirm
  | (.arm l, _) => .arm l
  | (.invoice, _) => .refund
  | _ => .settle

private theorem decoded (a : Seat) : recover (index a) = a.val := by
  obtain ⟨s, ok⟩ := a
  cases s with
  | negative n =>
    change Cursor.negative (min n 100) = Cursor.negative n
    exact congrArg _ (min_eq_left ok)
  | positive n =>
    change Cursor.positive (min n 100) = Cursor.positive n
    exact congrArg _ (min_eq_left (Nat.le_of_lt ok))
  | band | home | rise | confirm | arm | refund | settle => rfl

instance : Finite Seat := Finite.of_injective index fun a b eq =>
  Subtype.ext ((decoded a).symm.trans ((congrArg recover eq).trans (decoded b)))

private theorem First.seated (h : First g k d t) : Within t := by
  rcases h.2 with ⟨_, _, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩
  · exact trivial
  · exact Nat.le_refl _
  · exact trivial
  · exact trivial

theorem Strike.seated (h : Strike g s k d t) : Within t := by
  cases s with
  | negative i =>
    obtain ⟨small, _, _, next⟩ := h.2.2
    split at next
    · rcases next with rfl | rfl | ⟨_, _, rfl⟩ | rfl
      · exact Nat.zero_lt_succ _
      · exact trivial
      · exact trivial
      · exact trivial
    · rw [next]
      change i-1 < 100
      omega
  | positive i =>
    obtain ⟨small, _, _, rfl⟩ := h.2.2
    exact small.le
  | band i =>
    by_cases dot : i = .reflection
    · subst i
      exact First.seated h.2.2
    · rcases h.first dot with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact trivial
  | home =>
    rw [h.2.2.2.2]
    exact Nat.le_refl _
  | confirm =>
    obtain ⟨_, _, _, rfl⟩ := h.2.2
    exact trivial
  | refund =>
    obtain ⟨_, _, rfl⟩ := h.2.2
    exact trivial
  | rise | arm | settle => exact h.2.2.elim

private theorem early_eq (eq : g.dial k = g.dial j) (lo : k ≤ g.floor) : k = j := by
  have bound := congrArg (fun p => p.2.2.val) eq
  change min k (g.floor+1) = min j (g.floor+1) at bound
  omega

theorem eligible_eq (eq : g.dial k = g.dial j) : Eligible g k ↔ Eligible g j := by
  have endAt : g.addr stepSize ≤ g.floor := by
    have size := stepSize_pos
    have tall := g.tall
    have bound : g.shift ≤ g.charge := by unfold shift charge; omega
    unfold addr floor
    omega
  have real : g.Accept k ↔ g.Accept j := ⟨accepted eq, accepted eq.symm⟩
  unfold Eligible
  rw [real]
  refine or_congr_left ?_
  constructor
  · rintro ⟨lo, i, line⟩
    have same := early_eq eq (by omega)
    exact ⟨same ▸ lo, i, same ▸ line⟩
  · rintro ⟨lo, i, line⟩
    have same := early_eq eq.symm (by omega)
    exact ⟨same ▸ lo, i, same ▸ line⟩

theorem sync_add (eq : g.dial k = g.dial j) (i : Nat) : g.dial (k+i) = g.dial (j+i) := by
  induction i with
  | zero => exact eq
  | succ i ih => exact sync ih

theorem strike_eq (eq : g.dial k = g.dial j) : Strike g s k d t ↔ Strike g s j d t := by
  have valid := eligible_eq eq
  have real : g.Accept k ↔ g.Accept j := ⟨accepted eq, accepted eq.symm⟩
  have hit : Timer k ↔ Timer j := by
    have time {n m : Nat} (ok : Timer n) (h : g.dial n = g.dial m) : Timer m := by
      have cap : n ≤ g.floor := by
        have room := g.floor_high.2
        rcases ok with rfl | rfl
        · exact (fee_bounds false).2.le.trans room.le
        · exact (fee_bounds true).2.le.trans room.le
      exact early_eq h cap ▸ ok
    exact ⟨fun h => time h eq, fun h => time h eq.symm⟩
  have large := g.floor_high.2
  have lower := seed_small g
  have enough : 180*beat < 10000*stepSize := by decide
  simp only [dial, Prod.mk.injEq, Fin.mk.injEq] at eq
  have first : First g k d t ↔ First g j d t := by
    unfold First
    rw [show seed g ≤ k ↔ seed g ≤ j by omega, show 180*beat < k ↔ 180*beat < j by omega,
      show (k : Int)%2 = (j : Int)%2 by omega, show (k : Int)%41 = (j : Int)%41 by omega,
      show k%41 = j%41 by omega, hit]
  unfold Strike
  rw [show 0 < k ↔ 0 < j by omega]
  cases s with
  | band b =>
    cases b <;> simp only [first, show 180*beat < k ↔ 180*beat < j by omega,
      show (k : Int)%82 = (j : Int)%82 by omega, show g.floor < k ↔ g.floor < j by omega]
  | negative | positive | home | rise | confirm | arm | refund | settle =>
    simp only [valid, Choice, real, eq.1, show seed g ≤ k ↔ seed g ≤ j by omega,
      show 180*beat < k ↔ 180*beat < j by omega]

theorem rest_eq (eq : g.dial k = g.dial j) : Rest s k ↔ Rest s j := by
  have large := g.floor_high.2
  have enough : 180*beat < 10000*stepSize := by decide
  simp only [dial, Prod.mk.injEq, Fin.mk.injEq] at eq
  unfold Rest
  rw [show 0 < k ↔ 0 < j by omega]
  cases s with
  | band b =>
    cases b <;> simp only [show k = beat ↔ j = beat by omega,
      show 180*beat < k ↔ 180*beat < j by omega, show (k : Int)%82 = (j : Int)%82 by omega]
  | negative | positive | home | rise | confirm | arm | refund | settle =>
    simp only [show 180*beat < k ↔ 180*beat < j by omega, show k%41 = j%41 by omega,
      show (k : Int)%82 = (j : Int)%82 by omega]

end Planar.Relay
