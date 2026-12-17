import Planar.RelayReceivable

/-!
# The finite quantifiers of a funding check
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

namespace Model

variable {m : α → Rig} {a : α → Row} {l : α → List Row} {u : α → ℕ}
  (h : Model m) (g : Scale) (v : Primrec u)
include h v

theorem move (book : Primrec l) (p : Primrec a) :
    Attested fun x => ∀ d t, Strike g (unpack (a x)).cursor ((unpack (a x)).elapsed+1) d t →
      t ≠ .band .reflection → ∃ b ∈ (l x).map unpack, Serves g (u x) b t 0 ∧
        Fare.Link (m x) (unpack (a x)) d b := by
  letI := Fintype.ofFinite Seat
  let P := fun x d (t : Cursor) =>
    Strike g (unpack (a x)).cursor ((unpack (a x)).elapsed+1) d t → t ≠ .band .reflection →
      ∃ b ∈ (l x).map unpack, Serves g (u x) b t 0 ∧ Fare.Link (m x) (unpack (a x)) d b
  have test (d : ℤ) (t : Seat) : Attested fun x => P x d t.val :=
    Attested.whenTrue (strike g (fst.comp p) (ticked p) d (const t))
      (Attested.whenTrue (literal (t.val ≠ .band .reflection))
        (h.paid_successor g v book p d (const t) (const 0)))
  have cursor (d : ℤ) : Attested fun x => ∀ t : Seat, P x d t.val :=
    (fixed_cases (P := fun x (t : Seat) => P x d t.val) Finset.univ (test d)).iff
      fun _ => by simp
  refine (fixed_cases (P := fun x d => ∀ t : Seat, P x d t.val) trits cursor).iff ?_
  intro x
  constructor
  · intro paid d t hit
    exact paid d (trit (.inr hit.1)) ⟨t,hit.seated⟩ hit
  · exact fun full d _ t => full d t.val

theorem endAt (p : Primrec a) :
    Attested fun x => ∀ e b, Order g (u x) (unpack (a x)).cursor
      ((unpack (a x)).elapsed+1) e b →
      Fare.Paid (m x) (unpack (a x)) 1 ((m x).Z*(e+forecast (m x).clock b)) := by
  let P := fun x e b => Order g (u x) (unpack (a x)).cursor
    ((unpack (a x)).elapsed+1) e b →
    Fare.Paid (m x) (unpack (a x)) 1 ((m x).Z*(e+forecast (m x).clock b))
  have test (e : ℤ) (b : Bool) : Attested fun x => P x e b :=
    Attested.whenTrue (orders g v (fst.comp p) (ticked p) e b)
      (h.discharge p (times.comp h.Z (plus.comp (const (e:ℚ)) (h.forecast_cost b))))
  have both (e : ℤ) : Attested fun x => ∀ b, P x e b :=
    ((test e false).and (test e true)).iff fun _ => Bool.forall_bool.symm
  refine (fixed_cases (P := fun x e => ∀ b, P x e b) trits both).iff ?_
  intro x
  exact ⟨fun paid e b o => paid e (trit o.digit) b o,fun full e _ => full e⟩

end Model

end Search

end

end Planar.Relay
