import Planar.RelayWheel
import Planar.RelayLanguage

/-!
# Expanding each gap to a finite-state path

Paths run from the launch to the terminal register. As with matrix
products, the rightmost label acts first on a column.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- Paths with exact label sequences, including the empty path. -/
inductive Walk {σ α : Type} (edge : σ → α → σ → Prop) : σ → List α → σ → Prop
  | nil (x : σ) : Walk edge x [] x
  | step {x a y v z} : edge x a y → Walk edge y v z → Walk edge x (a :: v) z

/-- A finite alphabet. The long prediction is a single, fixed translation. -/
inductive Stroke
  | still | reflect | tick | plus | minus | forecast
  deriving DecidableEq, Fintype

/-- A column in the rational plane. -/
abbrev Column := Rat × Rat

/-- Matrix action of one stroke, before projective normalization. -/
def Stroke.act (c : Clock) : Stroke → Column → Column
  | .still, p => p
  | .reflect, (a, b) => (-a, b-a)
  | .tick, (a, b) => (c.Z*a, b)
  | .plus, (a, b) => (b+a, b)
  | .minus, (a, b) => (-b+a, b)
  | .forecast, (a, b) => (c.Z^beat*b+a, b)

/-- Matrix order, rather than drawing order, of the actions. -/
def render {α : Type} (act : α → Column → Column) (w : List α) (p : Column) :=
  w.foldr act p

/-- Either positioned at a cursor or already counting its gap. -/
abbrev Rail (g : Scale) := Seat × Option (Scale.Clock g)

/-- The only control point at which the reflection is applied. -/
def turn : Cursor → Stroke
  | .band .reflection => .reflect
  | _ => .still

/-- Select the sign of a pulse. -/
def Stroke.pulse (d : Int) := if d = 1 then Stroke.plus else Stroke.minus

/-- Finite labelled graph of the pulse score. -/
inductive Hop (g : Scale) : Rail g → Stroke → Rail g → Prop
  | enter (s : Seat) : Hop g (s, none) (turn s.val) (s, some (g.dial 0))
  | tick (s : Seat) (k : Nat) :
      Hop g (s, some (g.dial k)) .tick (s, some (g.dial (k+1)))
  | read (s t : Seat) {k d} (ok : Strike g s.val k d t.val) :
      Hop g (s, some (g.dial k)) (.pulse d) (t, none)
  | wait (s : Seat) {k} (ok : Rest s.val k) :
      Hop g (s, some (g.dial k)) .still (⟨.band .reflection, trivial⟩, none)
  | rise {k} (ok : Eligible g (k+beat)) :
      Hop g (⟨.rise, trivial⟩, some (g.dial k)) .forecast (⟨.band .reflection, trivial⟩, none)

/-- Launch position of the finite graph. -/
def top (g : Scale) : Rail g := (⟨.band .reflection, trivial⟩, none)

/-- Stop position, before the input-dependent terminal pulse. -/
def bottom (g : Scale) : Rail g := (⟨.negative 0, Nat.zero_le _⟩, none)

/-- Column at the stop position. -/
def terminal (c : Clock) (target : Nat) : Column := (-c.Z^target, c.echo target)

variable {g : Scale} {c : Clock} {s t : Seat} {k target n : Nat} {d : Int}
  {p : Column} {w : List Stroke} {i l : Rail g} {a : Stroke}

theorem render_cons {α : Type} (act : α → Column → Column) (a : α) (w : List α) (p : Column) :
    render act (a :: w) p = act a (render act w p) := rfl

theorem render_add {α : Type} (act : α → Column → Column) (w v : List α) (p : Column) :
    render act (w ++ v) p = render act w (render act v p) :=
  List.foldr_append

theorem face_twice (z : Cursor) (a b : Rat) : face z (face z a b).1 (face z a b).2 = (a,b) := by
  by_cases dot : z = .band .reflection
  · subst z
    simp [face]
  · rw [face_direct dot, face_direct dot]

theorem turn_face (c : Clock) (z : Cursor) (p : Column) :
    (turn z).act c p = face z p.1 p.2 := by
  cases z <;> try rfl
  case band b => cases b <;> rfl

theorem stroke_eq (c : Clock) (unit : d = 1 ∨ d = -1) (p : Column) :
    (Stroke.pulse d).act c p = (d*p.2+p.1, p.2) := by
  rcases unit with rfl | rfl <;> simp [Stroke.pulse, Stroke.act]

private def holds (g : Scale) (c : Clock) (target : Nat) (i : Rail g) (p : Column) :=
  match i.2 with
  | none => Play g c target i.1.val p.1 p.2
  | some e => ∀ k, g.dial k = e →
      let v := face i.1.val (c.Z^k*p.1) p.2
      Play g c target i.1.val v.1 v.2

private theorem earlier {j : Nat} (ok : Eligible g (j+beat))
    (tail : holds g c target (⟨.band .reflection, trivial⟩, none) p) :
    holds g c target (⟨.rise, trivial⟩, some (g.dial j)) (Stroke.act c .forecast p) := by
  intro k eq
  have live := (eligible_eq (sync_add eq beat)).mpr ok
  obtain ⟨x, y⟩ := p
  obtain ⟨m, path⟩ := tail
  exact ⟨m+1, Track.rise (x := x) (y := y) live path⟩

private theorem Hop.back (h : Hop g i a l) (tail : holds g c target l p) :
    holds g c target i (a.act c p) := by
  cases h with
  | enter s =>
    have hit := tail 0 rfl
    rw [turn_face]
    simpa only [pow_zero, one_mul, holds] using hit
  | tick s j =>
    intro k eq
    have hit := tail (k+1) (sync eq)
    simpa only [pow_succ, mul_assoc, Stroke.act] using hit
  | read s t ok =>
    intro k eq
    have hit := (strike_eq eq).mpr ok
    rw [stroke_eq c ok.1]
    exact Play.pulse k hit (face_twice _ _ _) tail
  | wait s ok =>
    intro k eq
    exact Play.wait k ((rest_eq eq).mpr ok) (face_twice _ _ _) tail
  | rise ok => exact earlier ok tail

private theorem Walk.back (path : Walk (Hop g) i w l) (endAt : holds g c target l p) :
    holds g c target i (render (Stroke.act c) w p) := by
  induction path with
  | nil => exact endAt
  | step edge _ ih => exact edge.back (ih endAt)

theorem Walk.track (path : Walk (Hop g) (top g) w (bottom g)) (c : Clock) (target : Nat) :
    let p := render (Stroke.act c) w (terminal c target)
    Play g c target (.band .reflection) p.1 p.2 :=
  path.back (p := terminal c target) (show holds g c target (bottom g) _ from ⟨_, Track.stop⟩)

end Planar.Relay
