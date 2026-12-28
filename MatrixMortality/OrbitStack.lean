import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# One stack for an orbit question

The head records a zero-distance word. Each stack frame records one
uncancelled step with the preceding zero-distance word, and a cached
orbit point. A cache may overflow. Cancellation then exposes the old
cache, not a recomputation from the overflow value.

Use the free monoid of fragments in the proof. An implementation can
store the action matrices instead of the fragments.
-/

namespace MatrixMortality.OrbitStack

variable {G X : Type*} [Monoid G] [MulAction G X]

/-- Distance from a vertex to its translate. The last law says that
a step which does not undo its predecessor extends the path. -/
structure Gauge (G : Type*) [Monoid G] where
  /-- Edge length of the path after all backtracking is removed. -/
  dist : G → ℕ
  base : dist 1 = 0
  triangle : ∀ a b, dist (a*b) ≤ dist a + dist b
  still : ∀ {a}, dist a = 0 → ∀ b, dist (a*b) = dist b ∧ dist (b*a) = dist b
  extend : ∀ {a b c}, dist a = 1 → dist b = 1 → dist (a*b) ≠ 0 →
    dist (b*c) = 1 + dist c → dist (a*(b*c)) = 1 + dist (b*c)

/-- The zero-distance head and the LIFO frames. -/
abbrev Tape (G X : Type*) := G × List (G × Option X)

variable (d : Gauge G) (keep : X → Bool) (start : X)

private def read : List (G × Option X) → Option X
  | [] => some start
  | (_, y) :: _ => y

private def next (g : G) (xs : List (G × Option X)) : Option X := do
  let x ← read start xs
  let y := g • x
  if keep y then some y else none

/-- Read a step of distance zero or one. -/
def step (a : G) (t : Tape G X) : Tape G X :=
  let z := a*t.1
  if d.dist z = 0 then (z, t.2)
  else
    let push := (1, (z, next keep start z t.2) :: t.2)
    match t.2 with
    | [] => push
    | (b, _) :: tail => if d.dist (z*b) = 0 then (z*b, tail) else push

/-- Words in matrix order: process the rightmost factor first. -/
def run (w : List G) : Tape G X :=
  w.foldr (step d keep start) (1, [])

/-- Apply the final head to the most recent surviving cache. -/
def result (t : Tape G X) : Option X :=
  (read start t.2).map (fun x => t.1 • x)

private def mass (xs : List (G × Option X)) := (xs.map Prod.fst).prod

omit [MulAction G X] in
private theorem add (a : G) (x : Option X) (xs : List (G × Option X)) :
    mass ((a, x) :: xs) = a * mass xs := by simp [mass]

private inductive Chain : List (G × Option X) → Prop where
  | nil : Chain []
  | push {a xs} : Chain xs → d.dist a = 1 →
      d.dist (a * mass xs) = 1 + d.dist (mass xs) →
      Chain ((a, next keep start a xs) :: xs)

private structure Faithful (t : Tape G X) (g : G) : Prop where
  rest : d.dist t.1 = 0
  chain : Chain d keep start t.2
  value : t.1 * mass t.2 = g

private theorem later {t : Tape G X} {g a : G}
    (ok : Faithful d keep start t g) (unit : d.dist a ≤ 1) :
    Faithful d keep start (step d keep start a t) (a*g) := by
  obtain ⟨u, xs⟩ := t
  obtain ⟨zero, chain, rfl⟩ := ok
  change d.dist u = 0 at zero
  have cost : d.dist (a*u) = d.dist a := (d.still zero a).2
  change Chain d keep start xs at chain
  simp only [step]
  split
  · next h => exact ⟨h, chain, mul_assoc ..⟩
  · next h =>
    have one : d.dist (a*u) = 1 := by omega
    cases chain with
    | nil =>
      have line : d.dist (a*u*mass ([] : List (G × Option X))) =
          1 + d.dist (mass ([] : List (G × Option X))) := by
        simp [mass, d.base, one]
      exact ⟨d.base, Chain.push Chain.nil one line, by simp [mass]⟩
    | @push b tail rest steps line =>
      simp only
      split
      · next cancel => exact ⟨cancel, rest, by simp only [add, mul_assoc]⟩
      · next apart =>
        have ext := d.extend one steps apart line
        exact ⟨d.base, Chain.push (Chain.push rest steps line) one (by rw [add]; exact ext),
          by simp only [add, one_mul, mul_assoc]⟩

private theorem built {w : List G} (small : ∀ a ∈ w, d.dist a ≤ 1) :
    Faithful d keep start (run d keep start w) w.prod := by
  induction w with
  | nil => exact ⟨d.base, Chain.nil, by simp [run, mass]⟩
  | cons a l ih =>
    exact later d keep start (ih fun b hb => small b (List.mem_cons_of_mem a hb))
      (small a List.mem_cons_self)

private theorem sound {xs : List (G × Option X)} (h : Chain d keep start xs)
    {x : X} (known : read start xs = some x) : mass xs • start = x := by
  induction h generalizing x with
  | nil => simpa [mass, read] using known
  | @push a tail _ _ _ ih =>
    rw [add, mul_smul]
    change next keep start a tail = some x at known
    cases hy : read start tail with
    | none => simp [next, hy] at known
    | some y =>
      rw [ih hy]
      simp [next, hy] at known
      exact known.2

/-- Only cuts with additive distance have to fit. -/
def Safe (g : G) : Prop :=
  ∀ a b : G, a*b = g → d.dist g = d.dist a + d.dist b → keep (b • start) = true

private theorem retained {xs : List (G × Option X)} (h : Chain d keep start xs) (g : G)
    (line : d.dist (g * mass xs) = d.dist g + d.dist (mass xs))
    (safe : Safe d keep start (g * mass xs)) :
    read start xs = some (mass xs • start) := by
  induction h generalizing g with
  | nil => simp [read, mass]
  | @push a tail _ unit dist ih =>
    have fit := safe _ _ rfl line
    rw [add] at line safe fit ⊢
    have high := d.triangle g a
    have low := d.triangle (g*a) (mass tail)
    rw [mul_assoc] at low
    have sub : d.dist (g*a*mass tail) = d.dist (g*a) + d.dist (mass tail) := by
      rw [mul_assoc]
      omega
    have found := ih (g*a) sub (by rw [mul_assoc]; exact safe)
    rw [mul_smul] at fit ⊢
    change next keep start a tail = _
    simp [next, found, fit]

/-- Reading a point from the machine never certifies a wrong hit. -/
theorem correct {w : List G} {x : X} (small : ∀ a ∈ w, d.dist a ≤ 1)
    (output : result start (run d keep start w) = some x) :
    w.prod • start = x := by
  obtain ⟨_, chain, value⟩ := built d keep start small
  unfold result at output
  obtain ⟨y, known, goal⟩ := Option.map_eq_some_iff.mp output
  rw [← value, mul_smul, sound d keep start chain known, goal]

/-- If the additive cuts fit, overflow in a cancelled excursion is harmless. -/
theorem complete {w : List G} (small : ∀ a ∈ w, d.dist a ≤ 1)
    (safe : Safe d keep start w.prod) :
    result start (run d keep start w) = some (w.prod • start) := by
  obtain ⟨zero, chain, value⟩ := built d keep start small
  rw [← value] at safe ⊢
  have known := retained d keep start chain _ (by rw [(d.still zero _).1, zero, zero_add]) safe
  rw [result, known, Option.map_some, mul_smul]

end MatrixMortality.OrbitStack
