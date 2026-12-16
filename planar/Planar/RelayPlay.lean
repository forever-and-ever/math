import Planar.RelayFocus

/-! # Spelling the divisions in the score -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale

/-- A path of some finite length with the given exact column. -/
def Play (g : Scale) (c : Clock) (target : Nat) (s : Cursor) (x y : Rat) :=
  ∃ n, Track g c target s n x y

/-- The resting register, immediately before its hundred pairs. -/
def Stored (g : Scale) (c : Clock) (target k : Nat) :=
  Play g c target entry (-c.Z^k) (c.echo k)

variable {g : Scale} {c : Clock} {target k m a b : Nat} {s t : Cursor}
  {d : Int} {x y u w : Rat} {long : Bool}

theorem Play.pulse (k : Nat) (hit : Strike g s k d t)
    (eq : face s x y = (c.Z^k*(d*w+u), w)) (tail : Play g c target t u w) :
    Play g c target s x y := by
  obtain ⟨_, run⟩ := tail
  exact ⟨_, .pulse hit eq run⟩

theorem Play.pass (k : Nat) (ne : s ≠ .band .reflection) (hit : Strike g s k d t)
    (line : x = c.Z^k*(d*y+u)) (tail : Play g c target t u y) : Play g c target s x y :=
  pulse k hit (by rw [face_direct ne, line]) tail

theorem Play.fire (k : Nat) (unit : d = 1 ∨ d = -1) (first : First g k d t)
    (head : x = c.Z^k* -(d*w+u)) (den : w = y-x) (tail : Play g c target t u w) :
    Play g c target (.band .reflection) x y := by
  have high := (seed_high g).trans_le first.1
  refine pulse k (d := d) ⟨unit, by omega, first⟩ ?_ tail
  change (-x, y-x) = _
  rw [← den, head, ← mul_neg, neg_neg]

theorem Play.wait (k : Nat) (ask : Rest s k) (eq : face s x y = (c.Z^k*u, w))
    (tail : Play g c target (.band .reflection) u w) : Play g c target s x y := by
  obtain ⟨_, run⟩ := tail
  exact ⟨_, .wait ask eq run⟩

theorem seed_small (g : Scale) : seed g < 2*beat := by
  have := Nat.mod_lt (g.addr stepSize) (show 0 < beat by decide)
  unfold seed; omega

theorem Eligible.ready (h : Eligible g k) : seed g ≤ k := by
  rcases h with ⟨ok, _⟩ | ⟨i, rfl, _⟩
  · exact ok
  · have := seed_small g
    have := g.deep i
    omega

private theorem regular {j l : Band} (high : 180*beat < k)
    (rule : plain j ((k : Int)%82) d = some l) (unit : d = 1 ∨ d = -1) :
    Cursor.band j ≠ .band .reflection ∧ Strike g (.band j) k d (.band l) := by
  have ne : j ≠ .reflection := by
    intro eq
    rw [eq] at rule
    simp [plain] at rule
  refine ⟨fun h => ne (Cursor.band.inj h), unit, by omega, ?_⟩
  cases j <;> first | contradiction | exact .inl ⟨high, l, rule, rfl⟩

private theorem time {j : Band}
    (rule : 180*beat < k ∧ waitFor j = some ((k : Int)%82)) :
    Cursor.band j ≠ .band .reflection ∧ Rest (.band j) k := by
  have ne : j ≠ .reflection := by
    intro eq
    have bad := rule.2
    rw [eq] at bad
    simp [waitFor] at bad
  refine ⟨fun h => ne (Cursor.band.inj h), (Nat.zero_le _).trans_lt rule.1, ?_⟩
  cases j <;> first | contradiction | exact rule

theorem performance (g : Scale) (c : Clock) (target : Nat) :
    Performance c.Z (180*beat) (Play g c target (.band .reflection))
      (fun j => Play g c target (.band j)) where
  once := fun hit => hit
  fire := by
    intro j d x y u w k high even rule ok head den tail
    have small := seed_small g
    exact Play.fire k ok ⟨by omega, .inl ⟨high, even, j, rule, rfl⟩⟩ head den tail
  pass := by
    intro j i d x y u k high rule ok head tail
    obtain ⟨ne, hit⟩ := regular (g := g) high rule ok
    exact Play.pass k ne hit head tail
  delay := by
    intro s x y u k rule line tail
    obtain ⟨ne, ask⟩ := time rule
    exact Play.wait k ask (by rw [face_direct ne, line]) tail

theorem Play.load (tag : k%41 = 12) (high : seed g ≤ k) (win : Stored g c target k) :
    Play g c target (.band .reflection) (-c.Z^k) 1 :=
  fire k (.inl rfl) ⟨high, .inr (.inl ⟨tag, .inl ⟨rfl, rfl⟩⟩)⟩
    (by unfold Clock.echo; push_cast; ring) (by unfold Clock.echo; ring) win

private theorem Play.strip (tag : k%41 = 12) (large : seed g ≤ k) (long : Bool)
    (win : Stored g c target k) :
    Play g c target (.band .reflection) (c.Z^(fee long)) (c.echo (k+fee long)) := by
  let f := fee long
  have high : seed g ≤ f := by
    have := seed_small g
    have := fee_far long
    unfold f; omega
  refine fire f (d := -1) (u := -c.Z^f + c.Z^(k+f)) (w := c.echo (k+f) - c.Z^f)
    (.inr rfl) ⟨high, .inr (.inr ⟨timer long, rfl⟩)⟩
    (by unfold Clock.echo f; push_cast; ring) rfl ?_
  exact fire f (d := 1) (.inl rfl) ⟨high, .inr (.inr ⟨timer long, rfl⟩)⟩
    (by rw [pow_add]; push_cast; ring) (by unfold Clock.echo; ring) (load tag large win)

theorem Play.pay (high : g.floor < a) (paid : a = g.addr m + fee long)
    (win : Stored g c target (g.addr m)) :
    Play g c target (.band .pay) (c.Z^a) (c.echo a) := by
  have big : 180*beat < g.addr m := by
    have := g.tall
    unfold addr beat
    omega
  have bound := seed_small g
  have room : 180*beat < a := by omega
  refine pass a (d := 1) (t := .refund) (u := -c.Z^a) (by simp)
    ⟨.inl rfl, by omega, .inr ⟨rfl, high, rfl, rfl⟩⟩
    (by unfold Clock.echo; push_cast; ring) ?_
  refine pass a (d := -1) (t := .settle) (u := c.Z^a) (by simp)
    ⟨.inr rfl, by omega, room, rfl, rfl⟩
    (by unfold Clock.echo; push_cast; ring) ?_
  rw [paid]
  exact wait (g.addr m) ⟨by omega, big, g.addr_tag m⟩
    (by rw [pow_add]; rfl) (strip (g.addr_tag m) (by omega) long win)

end Planar.Relay
