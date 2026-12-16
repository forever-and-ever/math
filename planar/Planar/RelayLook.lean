import Planar.RelayMass

/-!
# The observations required of a successful word

A cursor is inside a segment. It carries the rational data remaining
after subtracting the pulses already seen. A reflection loses the cursor:
the next segment can take the short plan or any of the four long exits.
Only the negative register test is charged against the finite witness
budget. No hypothesis requires a bound on the number of short plans.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- First gap of the progression ending at the first working address. -/
def seed (g : Scale) := beat + g.addr stepSize % beat

/-- An initial gap on that progression, or a legal working address. -/
def Eligible (g : Scale) (k : Nat) :=
  (seed g ≤ k ∧ ∃ j : Nat, k + j * beat = g.addr stepSize) ∨ g.Accept k

/-- Position at which the next pulse or a preceding wait is to be read. -/
inductive Cursor
  | band (lane : Band)
  | negative (pairs : Nat)
  | positive (pairs : Nat)
  | home
  | rise
  | confirm
  | arm (long : Bool)
  | refund
  | settle

/-- Successful continuations with at most the indicated budget. The
reflection lane takes its input immediately *before* the reflection. -/
abbrev Reading := Cursor → Nat → Rat → Prop

/-- The initial register test requires one hundred complete pairs. -/
def entry := Cursor.negative 100

/-- The first pulse after a reflection. The residual is taken at that
pulse. A finish requires exact equality, not just its low digit. -/
def Expose (target : Nat) (r : Reading) (n f : Nat) (d : Int) (x : Rat) : Prop :=
  (180 * beat < f ∧ (f : Int)%2 = 0 ∧
    ∃ j, burstExit ((f : Int)%41) d = some j ∧ r (.band j) n x) ∨
  (f%41 = 12 ∧ ((d = 1 ∧ r entry n x) ∨
    (d = -1 ∧ (r .home n x ∨ f = target ∧ x = 0)))) ∨
  (Timer f ∧ r (.band .reflection) n x)

/-- One observation at a reflection. The earlier short end is allowed
only before the first nonzero term. -/
def Flash (g : Scale) (target : Nat) (c : Clock) (r : Reading) :=
  ∀ {n k d v b}, Head c k d v b 1600 3200 →
    r (.band .reflection) n (c.Z^k*v/b) →
    let y := b - c.Z^k*v
    (beat < k ∧ r (.band .reflection) n (c.Z^(k-beat)*(-v)/y)) ∨
    (seed g ≤ k ∧ Expose target r n k (-d) ((-v+d*y)/y))

/-- A permitted delay consumes only zeros strictly before the pulse. -/
def Waits (c : Clock) (r : Reading) (n k : Nat) (v b : Rat) (tag : Nat → Prop) :=
  ∃ t, 180 * beat < t ∧ t < k ∧ tag t ∧
    r (.band .reflection) n (c.Z^(k-t)*v/b)

/-- From the menu only a dot, a matching pulse, a coded delay or
payment is possible. Dots use the reflection lane itself. -/
def Menu (g : Scale) (c : Clock) (r : Reading) :=
  ∀ {n s k d v b}, s ≠ Band.reflection → Head c k d v b →
    r (.band s) n (c.Z^k*v/b) →
    (180 * beat < k ∧ ∃ j, plain s ((k : Int)%82) d = some j ∧
      r (.band j) n ((v-d*b)/b)) ∨
    Waits c r n k v b (fun t => waitFor s = some ((t : Int)%82)) ∨
    (s = .pay ∧ g.floor < k ∧ d = 1 ∧ r .refund n ((v-b)/b))

/-- After the inspection pairs there can be another pair, a stop,
an anticipated positive pulse or either type of division. -/
def Command (g : Scale) (target : Nat) (r : Reading) (n k : Nat) (x : Rat) :=
  r (.positive 0) n x ∨ k = target ∨ r .rise n x ∨
  (g.Accept k ∧ k%82 = 12 ∧ r (.arm false) n x) ∨ r .confirm n x

/-- One-way observations only. In particular, the existence of a word
is not assumed for any arithmetic transition. -/
structure Lens (g : Scale) (target : Nat) (c : Clock) (r : Reading) : Prop where
  flash : Flash g target c r
  menu : Menu g c r
  home : ∀ {n k d v b}, Head c k d v b → r .home n (c.Z^k*v/b) →
    seed g ≤ k ∧ d = 1 ∧ r entry n ((v-b)/b)
  negative : ∀ {n j k d v b}, j ≤ 100 → Head c k d v b →
    r (.negative j) n (c.Z^k*v/b) →
    Eligible g k ∧ d = -1 ∧ ∃ l < n,
      if j = 0 then Command g target r l k ((v+b)/b)
      else r (.positive (j-1)) l ((v+b)/b)
  positive : ∀ {n j k d v b}, j < 100 → Head c k d v b →
    r (.positive j) n (c.Z^k*v/b) →
    Eligible g k ∧ d = 1 ∧ r (.negative j) n ((v-b)/b)
  confirm : ∀ {n k d v b}, Head c k d v b → r .confirm n (c.Z^k*v/b) →
    g.Accept k ∧ k%82 = 12 ∧ d = 1 ∧ r (.arm true) n ((v-b)/b)
  rise : ∀ {n k d v b}, Head c k d v b → r .rise n (c.Z^k*v/b) →
    ∃ t, t < k ∧ Eligible g (t+beat) ∧
      r (.band .reflection) n ((c.Z^(k-t)*v-c.Z^beat*b)/b)
  arm : ∀ {n long k d v b}, Head c k d v b → r (.arm long) n (c.Z^k*v/b) →
    Waits c r n k v b (fun t => (t : Int)%82 = phase long)
  refund : ∀ {n k d v b}, Head c k d v b → r .refund n (c.Z^k*v/b) →
    180 * beat < k ∧ d = -1 ∧ r .settle n ((v+b)/b)
  settle : ∀ {n k d v b}, Head c k d v b → r .settle n (c.Z^k*v/b) →
    Waits c r n k v b (fun t => t%41 = 12)

variable {g : Scale} {k : Nat}

theorem seed_high (g : Scale) : beat < seed g := by
  have tag := g.addr_tag stepSize
  by_contra! h
  have rem : g.addr stepSize % beat = 0 := by unfold seed at h; omega
  have div := (show 41 ∣ beat by exact ⟨stepSize, rfl⟩).trans (Nat.dvd_of_mod_eq_zero rem)
  have bad := Nat.mod_eq_zero_of_dvd div
  omega

theorem seed_tag (g : Scale) : seed g % 41 = 12 := by
  have tag := g.addr_tag stepSize
  have zero : beat%41 = 0 := by decide
  have eq := congrArg (fun x : Nat => x%41) (Nat.mod_add_div (g.addr stepSize) beat)
  rw [Nat.add_mod, Nat.mul_mod, zero, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod] at eq
  rw [seed, Nat.add_mod, zero, zero_add, Nat.mod_mod, eq, tag]

theorem Eligible.high (h : Eligible g k) : beat < k := by
  rcases h with ⟨a, _⟩ | ⟨m, rfl, _⟩
  · exact (seed_high g).trans_le a
  · have := g.deep m
    omega

end Planar.Relay
