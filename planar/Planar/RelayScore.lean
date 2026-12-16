import Planar.RelayRead

/-!
# A fixed pulse score

The input is a point, not a test in the score. Read backwards from
(−Z^target, 1+Z^target) at the last negative cursor. All instructions
are equality tests on two homogeneous coordinates. There are no
divisibility guards on those coordinates and no prices in the score.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- A post-reflection pulse. -/
def First (g : Scale) (k : Nat) (d : Int) (t : Cursor) : Prop :=
  seed g ≤ k ∧
    ((180*beat < k ∧ (k : Int)%2 = 0 ∧
      ∃ j, burstExit ((k : Int)%41) d = some j ∧ t = .band j) ∨
    (k%41 = 12 ∧ ((d = 1 ∧ t = entry) ∨ (d = -1 ∧ t = .home))) ∨
    (Timer k ∧ t = .band .reflection))

/-- A negative pulse may close the compulsory inspection pairs or
select an instruction. -/
def Choice (g : Scale) (k : Nat) (t : Cursor) :=
  t = .positive 0 ∨ t = .rise ∨
    (g.Accept k ∧ k%82 = 12 ∧ t = .arm false) ∨ t = .confirm

/-- A signed pulse measured from the previous cursor. -/
def Strike (g : Scale) (s : Cursor) (k : Nat) (d : Int) (t : Cursor) : Prop :=
  (d = 1 ∨ d = -1) ∧ 0 < k ∧
    match s with
    | .negative j => j ≤ 100 ∧ Eligible g k ∧ d = -1 ∧
        if j = 0 then Choice g k t else t = .positive (j-1)
    | .positive j => j < 100 ∧ Eligible g k ∧ d = 1 ∧ t = .negative j
    | .home => seed g ≤ k ∧ d = 1 ∧ t = entry
    | .confirm => g.Accept k ∧ k%82 = 12 ∧ d = 1 ∧ t = .arm true
    | .refund => 180*beat < k ∧ d = -1 ∧ t = .settle
    | .band .reflection => First g k d t
    | .band lane =>
      (180*beat < k ∧ ∃ j, plain lane ((k : Int)%82) d = some j ∧ t = .band j) ∨
      (lane = .pay ∧ g.floor < k ∧ d = 1 ∧ t = .refund)
    | .rise | .arm _ | .settle => False

/-- The next operation after a delay is always a reflection. -/
def Rest (s : Cursor) (k : Nat) :=
  0 < k ∧ match s with
    | .band .reflection => k = beat
    | .band lane => 180*beat < k ∧ waitFor lane = some ((k : Int)%82)
    | .settle => 180*beat < k ∧ k%41 = 12
    | .arm long => 180*beat < k ∧ (k : Int)%82 = phase long
    | _ => False

/-- A written pair may be read directly or reflected. The test on
the lane, rather than the word, selects which. -/
def face : Cursor → Rat → Rat → Rat × Rat
  | .band .reflection, a, b => (-a, b-a)
  | _, a, b => (a, b)

/-- An exact backward path. The extra unit at the endpoint allows the
final register test to consume one unit of budget. -/
inductive Track (g : Scale) (c : Clock) (target : Nat) : Cursor → Nat → Rat → Rat → Prop
  | stop : Track g c target (.negative 0) 1 (-c.Z^target) (c.echo target)
  | pulse {s k d t n x y a b} (hit : Strike g s k d t)
      (eq : face s a b = (c.Z^k*(d*y+x), y))
      (tail : Track g c target t n x y) : Track g c target s (n+1) a b
  | wait {s k n x y a b} (pause : Rest s k)
      (eq : face s a b = (c.Z^k*x, y))
      (tail : Track g c target (.band .reflection) n x y) : Track g c target s (n+1) a b
  | rise {k n x y} (valid : Eligible g (k+beat))
      (tail : Track g c target (.band .reflection) n x y) :
      Track g c target .rise (n+1) (c.Z^k*(c.Z^beat*y+x)) y

/-- The current point of a track, independent of the choice of scale. -/
def trace (g : Scale) (c : Clock) (target : Nat) : Reading :=
  fun s n z => ∃ l ≤ n, ∃ a b, Track g c target s l a b ∧ z = a/b

variable {g : Scale} {c : Clock} {s t : Cursor} {n k target : Nat} {d e : Int}
  {a b u v x y : Rat}

theorem low_mul (h : Minor c x d) (l : Minor c y e) : Minor c (x*y) (d*e) := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := l
  exact ⟨(d : c.ring)*j + i*e + (⟨_, c.mem⟩ : c.ring)*i*j, by push_cast; ring⟩

theorem low_delay (h : Minor c x d) (pos : 0 < k) : Minor c (c.Z^k*x) 0 := by
  have step := Price.one.distant (c := c) pos
  rw [mul_one] at step
  simpa only [zero_mul] using low_mul step h

theorem face_direct (ne : s ≠ .band .reflection) (a b : Rat) : face s a b = (a,b) := by
  cases s <;> try rfl
  case band lane => cases lane <;> first | rfl | contradiction

theorem unface (eq : face s a b = (u, v)) (lo : Minor c u 0) (hi : Minor c v 1) :
    Minor c a 0 ∧ Minor c b 1 := by
  by_cases mirror : s = .band .reflection
  · subst s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    have left : Minor c a 0 := by simpa using low_neg lo
    have right : Minor c b 1 := by simpa using low_more hi left
    exact ⟨left, right⟩
  · have same : face s a b = (a,b) := by
      exact face_direct mirror a b
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (same.symm.trans eq)
    exact ⟨lo, hi⟩

theorem Track.low (path : Track g c target s n a b) (pos : 0 < target) :
    Minor c a 0 ∧ Minor c b 1 := by
  induction path with
  | stop =>
    have step := Price.one.distant (c := c) pos
    simpa only [mul_one, neg_zero] using And.intro (low_neg step) (c.echo_low pos)
  | @pulse s k d t n x y a b hit eq tail ih =>
    exact unface eq (low_delay (low_more (low_mul (low_literal c d) ih.2) ih.1) hit.2.1) ih.2
  | wait pause eq _ ih =>
    exact unface eq (low_delay ih.1 pause.1) ih.2
  | @rise k _ _ _ valid tail ih =>
    have size : 0 < k := by have := valid.high; omega
    exact ⟨low_delay (low_more (low_delay ih.2 (by decide : 0 < beat)) ih.1) size, ih.2⟩

theorem Strike.first {j : Band} (hit : Strike g (.band j) k d t)
    (ne : j ≠ .reflection) :
    (180*beat < k ∧ ∃ i, plain j ((k : Int)%82) d = some i ∧ t = .band i) ∨
      (j = .pay ∧ g.floor < k ∧ d = 1 ∧ t = .refund) := by
  cases j <;> first | contradiction | exact hit.2.2

theorem Rest.band {j : Band} (wait : Rest (.band j) k) (ne : j ≠ .reflection) :
    180*beat < k ∧ waitFor j = some ((k : Int)%82) := by
  cases j <;> first | contradiction | exact wait.2

end Planar.Relay
