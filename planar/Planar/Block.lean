import Planar.Thin

/-!
# Scans of the guessing pattern

Only a negative pulse at the second position can permit an earlier
split. At that position reading an ordinary zero or making a split
must both be considered.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {A B D d E : Int} {i j : Phase} {k : Nat} {q : Chart}

/-- Neither the pulse nor any split before it is readable. -/
def Block (q : Chart) (j : Phase) (d : Int) :=
  (d=1 ∨ d=2 ∨ d= -3 ∨ d= -2 ∨ (d= -1 ∧ j≠1)) ∧
    -100 ≤ q.val j+d ∧ q.val j+d≤30000 ∧ q.Only j (q.val j+d) []

instance (q : Chart) (j : Phase) (d : Int) : Decidable (Block q j d) := by
  unfold Block; infer_instance

theorem block (pk : 0<k) (u : Fresh B) (eq : A=P^k*D)
    (phase : ahead i (k-1)=j) (lead : P ∣ D-d) (bad : Block q j d) :
    t.start q i ink A B ⤳ dead := by
  rw [eq]
  exact (t.uninterrupted pk u lead phase bad.1).thenDo
    (t.blocked _ (signal_head q j u.unit (unit_digit u lead) bad.2.1 bad.2.2.1) bad.2.2.2)

/-- An ordinary bit cancels the leading term, without a coordinate change. -/
def Pass (q : Chart) (j : Phase) (d : Int) (b : Bool) :=
  (d=1 ∨ d= -1 ∧ j≠1) ∧ -100 ≤ q.val j+d ∧ q.val j+d≤30000 ∧
    q.Only j (q.val j+d) [Key.bit b] ∧ q.allows j b ∧
    q.atBit j+ink*d=dye b+P*q.atBit (ahead j 1)

instance (q : Chart) (j : Phase) (d : Int) (b : Bool) : Decidable (Pass q j d b) := by
  unfold Pass; infer_instance

theorem pass {b : Bool} (pk : 0<k) (u : Fresh B) (eq : A=P^k*D)
    (phase : ahead i (k-1)=j) (lead : P ∣ D-d) (yes : Pass q j d b)
    (cut : D-d*B=E) : t.start q i ink A B ⤳ t.start q (ahead j 1) ink E B := by
  obtain ⟨no,lo,hi,one,allow,act⟩ := yes
  rw [eq]
  have scan := t.uninterrupted (q := q) pk u lead phase
    (no.imp_right fun h => .inr (.inr (.inr h)))
  have see := signal_head q j u.unit (unit_digit u lead) lo hi
  refine scan.thenDo (t.erase _ see one allow ?_)
  exact cut_change (q := q) (i := j) act (by rw [← cut]; ring)

/-- The potential splits precisely before a negative pulse in position two. -/
structure Bids (t : Test) (k : Nat) (D B : Int) (out : Flow) : Prop where
  sound : ∀ {f : Nat}, 0<f → f<k → f%13=1 → ∀ n, (t.leave ink D B f).within n → out.within n
  realize : out.succeeds → ∃ f, 0<f ∧ f+13<k ∧ f%13=1 ∧ (t.leave ink D B f).succeeds

theorem no_bids (bad : ∀ {f : Nat}, 0<f → f<k → f%13=1 → t.leave ink D B f ⤳ dead) :
    t.Bids k D B dead :=
  ⟨fun pos lt rf => (bad pos lt rf).1,False.elim⟩

theorem intercept {out : Flow} (bg : q=.guess ∨ q=.confirm)
    (pk : 0<k) (u : Fresh B) (eq : A=P^k*D) (phase : ahead i (k-1)=1)
    (lead : P ∣ D- -1) (cut : D+B=E)
    (bad : t.start q 2 ink E B ⤳ dead) (other : t.Bids k D B out) :
    t.start q i ink A B ⤳ out := by
  have scan := t.unfold_scan q ink pk u.unit eq phase
  have stop : t.atPulse q 1 ink D B k ⤳ dead := by
    have checks : q.val 1=1 ∧ q.Only 1 0 [.zero] ∧ q.allows 1 false ∧
        q.atBit 1+ink*(-1)=dye false+P*q.atBit (ahead 1 1) := by
      rcases bg with rfl|rfl <;> decide
    obtain ⟨v,on,yes,change⟩ := checks
    have see := signal_head q 1 u.unit (unit_digit u lead) (by rw [v]; decide) (by rw [v]; decide)
    rw [v,show (1:Int)+ -1=0 by decide] at see
    have a := cut_change (q := q) (i := 1) (b := false) (s := ink) (t := ink)
      (B := B) (U := E) (D := D) change (by rw [← cut]; ring)
    exact (t.erase (b := false) _ see on yes a).thenDo bad
  have dj : (i.val+(k-1))%13=1 := congrArg Fin.val phase
  refine scan.thenDo (Flow.right stop ?_)
  constructor
  · rintro n ⟨m,early,slot,hit⟩
    have off : (i.val+m)%13=0 := congrArg Fin.val (Chart.slots slot).2
    exact other.sound (f := k-1-m) (by omega) (by omega) (by omega) n hit
  · intro h
    obtain ⟨f,p,lt,rf,win⟩ := other.realize h
    refine ⟨k-1-f,by omega,by omega,?_,?_⟩
    · rw [advance_phase (i := i) (k := k-1-f) (j := 0) (by change (i.val+(k-1-f))%13=0; omega)]
      rcases bg with rfl|rfl <;> rfl
    · rwa [show k-1-(k-1-f)=f by omega]

end Planar.Sieve.Test
