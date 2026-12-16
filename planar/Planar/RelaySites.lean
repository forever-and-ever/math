import Planar.RelayRig

/-!
# Physical sites of the pulse controller

A site records the unread rational number and the data still to be
compared there. The latter is already reflected at the start of a
segment. A certificate may run until the next matching internal pulse,
or as far as a gate at or before the first possible mismatch.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- A digit-chart point at a cursor, with the untested signal there. -/
abbrev Sites := Cursor → ℚ → ℚ → Prop

/-- A signed last pulse, a silent wait, an anticipation or a stop request. -/
inductive Order (g : Scale) (target : ℕ) : Cursor → ℕ → ℤ → Bool → Prop where
  | dot {s j e} (hit : Strike g s j e (.band .reflection)) : Order g target s j e false
  | wait {s j} (time : Rest s j) : Order g target s j 0 false
  | rise {j} (valid : Eligible g (j+beat)) : Order g target .rise j 0 true
  | stop : Order g target (.negative 0) target (-1) false

/-- The forecast removes a pulse exactly one beat later. -/
def forecast (c : Clock) (later : Bool) := if later then c.Z^beat else 0

/-- At a pause the chosen pulse and continuation are already fixed,
but the following gap is not. -/
def Inside (a : Sites) (g : Scale) (s : Cursor) (k : ℕ) (d : ℤ) (v x : ℚ) :=
  ∃ t, t ≠ .band .reflection ∧ Strike g s k d t ∧ a t x (v-d)

/-- The quantity passed to a gate. A proposed end at the first mismatch
is allowed: the gate itself has to exclude it. Only the adjusted finish
has one further frame before the marker. -/
def AtGate (m : Rig) (g : Scale) (target : ℕ) (s : Cursor) (k : ℕ) (d : ℤ) (v z : ℚ) :=
  (∃ j ≤ k, ∃ e later, Order g target s j e later ∧
    z = m.Z^(k-j)*v-e-forecast m.clock later) ∨
  (s = .band .reflection ∧ k = target ∧ d = -1 ∧
    z = (v+1)/m.r^m.plate.frame+(1-m.dial.edge))

/-- What has to be checked on the frame layout for the sound direction.
The two covers are certificates about rational expansions, independent
of a witness and its length. -/
structure Layout (m : Rig) (g : Scale) (target : ℕ) (a : Sites) : Prop where
  /-- Each reflection forgets all finite control. -/
  fresh : ∀ x z, a (.band .reflection) x z ↔ x = input m.dial z
  /-- Only the launch can handle the off-grid initial signal. -/
  launch : Cover m.dial m.place m.radius m.ink (fun _ => False)
    (fun z => z = -m.Z^(seed g)) true (input m.dial (1+m.dial.edge))
  /-- One controlled interval up to the first pulse or earlier end. -/
  cover : ∀ {s : Cursor} {k : ℕ} {d : ℤ} {u x : ℚ}, 0 < k → d ≠ 0 → |d| < 100 →
    Meter m.place 1000000 u → a s x (m.Z^k*(d+m.Z*u)) →
    Cover m.dial m.place m.radius m.ink (Inside a g s k d (d+m.Z*u))
      (AtGate m g target s k d (d+m.Z*u)) true x

/-- Only the origin applies an inversion before consuming digits. -/
def orient : Cursor → ℚ → ℚ
  | .band .reflection, v => ReturnHinge.flip v
  | _, v => v

/-- Successful physical suffixes with the actual remaining length budget. -/
def witness (m : Rig) (a : Sites) : Reading :=
  fun s n z => ∃ x, a s x (orient s z) ∧ ReturnHinge.Walk m.dial m.place n x

variable {m : Rig} {a : Sites} {g : Scale} {target n l k : ℕ}
  {s : Cursor} {d : ℤ} {x y z : ℚ}

theorem orient_direct (ne : s ≠ .band .reflection) (x : ℚ) : orient s x = x := by
  cases s with
  | band lane => cases lane <;> first | rfl | contradiction
  | _ => rfl

theorem witness.weaken (run : witness m a s l x) (le : l ≤ n) : witness m a s n x := by
  obtain ⟨_,site,w⟩ := run
  exact ⟨_,site,w.weaken le⟩

theorem Layout.reflected (p : Layout m g target a)
    (w : ReturnHinge.Walk m.dial m.place n (input m.dial (ReturnHinge.flip x))) :
    witness m a (.band .reflection) n x :=
  ⟨_,(p.fresh _ _).mpr rfl,w⟩

theorem Layout.start (p : Layout m g target a) (dead : m.dead) :
    ∃ n, witness m a (.band .reflection) n (-m.clock.Z^(seed g)) := by
  obtain ⟨n,path⟩ := m.launch.mp dead
  have start : ReturnHinge.Walk m.dial m.place n (input m.dial (1+m.dial.edge)) :=
    ⟨n,le_rfl,6,le_rfl,path⟩
  rcases p.launch.follow m.account start with ⟨_,bad,_⟩|⟨_,rfl,out⟩
  · exact bad.elim
  · have num := (Price.power m.clock (seed g)).neg
    have exit : Exit m.dial m.place n (-m.clock.Z^(seed g)/1) := by rw [div_one]; exact out
    obtain ⟨_,_,_,w⟩ := m.closed num Price.one (low_one _) (by decide) exit
    exact ⟨_,p.reflected (by simpa only [div_one] using w)⟩

end Planar.Relay
