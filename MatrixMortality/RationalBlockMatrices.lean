import MatrixMortality.RationalBlockMatch
import MatrixMortality.EffectiveRational
import MatrixMortality.TerminalTile

/-!
# Matrix registers for unary block certificates

Columns advance in chronological order; the corresponding matrix word is reversed.
The two emitters share a single scalar invariant.
-/

namespace MatrixMortality.RationalBlock

open scoped Matrix

/-- Data needed by the finite matrix charts, independent of their scalar interpreter. -/
structure Weights (R : Type*) where
  /-- Advance of the input place at a commit. -/
  stride : R
  /-- Scaled terminal-marker coefficient. -/
  stop : R
  /-- Negative value of the initial produced prefix. -/
  initialDebt : R
  /-- Position immediately after the initial produced prefix. -/
  initialPlace : R
  /-- Negative contribution of a selected production at unit place. -/
  debt : TagLetter → R
  /-- Change of output place for the selected production. -/
  place : TagLetter → R

/-- Numerical chart of the initial tape and the two shifted productions. -/
def weights (b : ℕ) (initial body : List TagLetter) : Weights ℚ where
  stride := base b
  stop := marker b
  initialDebt := -(scale b * letterValue b initial)
  initialPlace := radix b ^ initial.length
  debt h := -(scale b * letterValue b (output body h))
  place h := radix b ^ (output body h).length

/-- A block digit selects its head by parity. -/
def bit : TagLetter → ℕ
  | .b => 0
  | .c => 1

theorem head_twice (n : ℕ) (h : TagLetter) : head (2*n + bit h) = h := by
  cases h <;> simp [head, bit, Nat.add_mod]

namespace Weights

variable {R : Type*} [FractionArithmetic R]

/-- Initial discrepancy and input/output places. -/
def start₃ (w : Weights R) : Fin 3 → R := ![w.initialDebt, 1, w.initialPlace]

/-- Complete both streams with the terminal marker and compare. -/
def read₃ (w : Weights R) : Fin 3 → R := ![1, w.stop, -w.stop]

/-- Put the initial output place in the even channel. -/
def start₄ (w : Weights R) : Fin 4 → R := ![w.initialDebt, 1, w.initialPlace, 0]

/-- Test the terminal coefficient independently of the pending parity. -/
def read₄ (w : Weights R) : Fin 4 → R := ![1, w.stop, -w.stop, -w.stop]

/-- Add a fixed multiple of the current input place. -/
def pulse (increment : R) : Square (Fin 3) R :=
  !![1, increment, 0; 0, 1, 0; 0, 0, 1]

/-- Seal the guessed block and append the selected output. -/
def commit (w : Weights R) (n : R) (h : TagLetter) : Square (Fin 3) R :=
  !![1, n, w.debt h; 0, w.stride, 0; 0, 0, w.place h]

/-- One stride-two unary control and one commit for each parity. -/
def ternary (w : Weights R) : Option TagLetter → Square (Fin 3) R
  | none => pulse ((2 : ℕ) : R)
  | some h => w.commit (bit h : R) h

/-- Add one input place and interchange the two output channels. -/
def tick : Square (Fin 4) R := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- Append the parity-selected word and restore the even channel. -/
def latch (w : Weights R) : Square (Fin 4) R :=
  !![1, 0, w.debt .b, w.debt .c; 0, w.stride, 0, 0;
     0, 0, w.place .b, w.place .c; 0, 0, 0, 0]

/-- The tick and latch acting on the four registers. -/
def binary (w : Weights R) : Bool → Square (Fin 4) R
  | false => tick
  | true => w.latch

end Weights

section Execution

variable (b : ℕ) (initial body : List TagLetter)

/-- Register invariant after completed guesses and an unfinished digit. -/
def state (g : List ℕ) (t : ℕ) : Fin 3 → ℚ :=
  ![value (base b) g + t * base b ^ g.length - scale b * letterValue b (tape initial body g),
    base b ^ g.length, radix b ^ (tape initial body g).length]

theorem state_start : state b initial body [] 0 = (weights b initial body).start₃ := by
  simp [state, value, tape, Weights.start₃, weights]

theorem state_read (g : List ℕ) (t : ℕ) :
    (weights b initial body).read₃ ⬝ᵥ state b initial body g t = 0 ↔
      Accepts b initial body g t := by
  simp [Weights.read₃, weights, state, dotProduct, Fin.sum_univ_succ, Accepts,
    value_append, value]
  constructor <;> intro heq <;> linarith

theorem pulse_state (n : ℕ) (g : List ℕ) (t : ℕ) :
    Weights.pulse (n : ℚ) *ᵥ state b initial body g t = state b initial body g (t+n) := by
  funext i
  fin_cases i <;> simp [Weights.pulse, state, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

theorem commit_state (g : List ℕ) (t n : ℕ) :
    (weights b initial body).commit (n : ℚ) (head (t+n)) *ᵥ state b initial body g t =
      state b initial body (g ++ [t+n]) 0 := by
  have tape_snoc : tape initial body (g ++ [t+n]) =
      tape initial body g ++ output body (head (t+n)) := by simp [tape, List.append_assoc]
  funext i
  fin_cases i <;>
    simp [Weights.commit, weights, state, tape_snoc, letterValue_append, value_append, value,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, pow_add] <;> ring

/-- The fourth coordinate records the parity of the unfinished block, not its value. -/
def split (t : ℕ) (v : Fin 3 → ℚ) : Fin 4 → ℚ :=
  if t % 2 = 0 then ![v 0, v 1, v 2, 0] else ![v 0, v 1, 0, v 2]

theorem split_start : split 0 (state b initial body [] 0) = (weights b initial body).start₄ := by
  rw [state_start]
  rfl

theorem split_read (t : ℕ) (v : Fin 3 → ℚ) :
    (weights b initial body).read₄ ⬝ᵥ split t v = (weights b initial body).read₃ ⬝ᵥ v := by
  by_cases even : t % 2 = 0 <;> simp [split, even, Weights.read₄, Weights.read₃,
    dotProduct, Fin.sum_univ_succ]

theorem tick_split (v : Fin 3 → ℚ) (t : ℕ) :
    Weights.tick *ᵥ split t v = split (t+1) (Weights.pulse (1 : ℚ) *ᵥ v) := by
  by_cases even : t % 2 = 0
  · have odd : (t+1) % 2 ≠ 0 := by omega
    funext i
    fin_cases i <;> simp [Weights.tick, Weights.pulse, split, even, odd,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · have next : (t+1) % 2 = 0 := by omega
    funext i
    fin_cases i <;> simp [Weights.tick, Weights.pulse, split, even, next,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem latch_split (w : Weights ℚ) (v : Fin 3 → ℚ) (t : ℕ) :
    w.latch *ᵥ split t v = split 0 (w.commit 0 (head t) *ᵥ v) := by
  by_cases even : t % 2 = 0 <;> funext i <;> fin_cases i <;>
    simp [Weights.latch, Weights.commit, split, head, even,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

end Execution

/-- Reachability by any control word, including the empty word. -/
private def Orbit {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (u v : Fin n → ℚ) : Prop := ∃ word : List α, wordProduct m word *ᵥ u = v

private theorem Orbit.start {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ) (u : Fin n → ℚ) :
    Orbit m u u := ⟨[], by simp⟩

private theorem Orbit.step {α : Type*} {n : ℕ} {m : α → Square (Fin n) ℚ}
    {u v : Fin n → ℚ} (path : Orbit m u v) (a : α) : Orbit m u (m a *ᵥ v) := by
  obtain ⟨word, hw⟩ := path
  exact ⟨a :: word, by rw [wordProduct_cons, ← Matrix.mulVec_mulVec, hw]⟩

/-- A two-operation register that counts unary pulses and commits the completed digit. -/
private theorem orbit_counter {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ) (pulse : α) (commit : ℕ → α)
    (tick : ∀ g t, m pulse *ᵥ v g t = v g (t+1))
    (waits : ℕ → ℕ)
    (push : ∀ g x, m (commit x) *ᵥ v g (waits x) = v (g ++ [x]) 0) (g : List ℕ) :
    Orbit m (v [] 0) (v g 0) := by
  induction g using List.reverseRecOn with
  | nil => exact Orbit.start _ _
  | append_singleton gs x ih =>
    have run (t : ℕ) : Orbit m (v [] 0) (v gs t) := by
      induction t with
      | zero => exact ih
      | succ t prev => simpa only [tick] using prev.step pulse
    simpa only [push] using (run (waits x)).step (commit x)

variable (b : ℕ) (initial body : List TagLetter)

private theorem ternary_push (g : List ℕ) (t : ℕ) (h : TagLetter) :
    (weights b initial body).ternary (some h) *ᵥ state b initial body g (2*t) =
      state b initial body (g ++ [2*t + bit h]) 0 := by
  simpa [Weights.ternary, head_twice] using commit_state b initial body g (2*t) (bit h)

private theorem ternary_tick (g : List ℕ) (t : ℕ) :
    (weights b initial body).ternary none *ᵥ state b initial body g (2*t) =
      state b initial body g (2*(t+1)) := by
  simpa [Weights.ternary, Nat.mul_add] using pulse_state b initial body 2 g (2*t)

private theorem binary_tick (g : List ℕ) (t : ℕ) :
    (weights b initial body).binary false *ᵥ split t (state b initial body g t) =
      split (t+1) (state b initial body g (t+1)) := by
  rw [Weights.binary, tick_split, ← pulse_state b initial body 1]
  rfl

private theorem binary_push (g : List ℕ) (t : ℕ) :
    (weights b initial body).binary true *ᵥ split t (state b initial body g t) =
      split 0 (state b initial body (g ++ [t]) 0) := by
  rw [Weights.binary, latch_split]
  simpa using congrArg (split 0) (commit_state b initial body g t 0)

private theorem bit_head (n : ℕ) : bit (head n) = n%2 := by
  by_cases even : n%2 = 0
  · simp [head, even, bit]
  · have odd : n%2 = 1 := by omega
    simp [head, bit, odd]

private theorem sound_orbit {α : Type*} {n : ℕ} (m : α → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ)
    (closed : ∀ a g t, ∃ g' t', m a *ᵥ v g t = v g' t') (word : List α) :
    ∃ g t, wordProduct m word *ᵥ v [] 0 = v g t := by
  induction word with
  | nil => exact ⟨[], 0, by simp⟩
  | cons a w ih =>
    obtain ⟨g, t, reached⟩ := ih
    obtain ⟨g', t', next⟩ := closed a g t
    exact ⟨g', t', by rw [wordProduct_cons, ← Matrix.mulVec_mulVec, reached, next]⟩

/-- Arbitrary binary control words enumerate exactly all lists of completed
unary waits with an arbitrary pending wait. -/
theorem binary_counter_iff {n : ℕ} (m : Bool → Square (Fin n) ℚ)
    (v : List ℕ → ℕ → Fin n → ℚ) (test : (Fin n → ℚ) → Prop)
    (tick : ∀ g t, m false *ᵥ v g t = v g (t+1))
    (push : ∀ g t, m true *ᵥ v g t = v (g ++ [t]) 0) :
    (∃ word, test (wordProduct m word *ᵥ v [] 0)) ↔ ∃ g t, test (v g t) := by
  constructor
  · rintro ⟨word, yes⟩
    obtain ⟨g, t, reached⟩ := sound_orbit m v (fun a g t => by
      cases a with
      | false => exact ⟨_, _, tick g t⟩
      | true => exact ⟨_, _, push g t⟩) word
    exact ⟨g, t, reached ▸ yes⟩
  · rintro ⟨g, t, yes⟩
    have path (k : ℕ) : Orbit m (v [] 0) (v g k) := by
      induction k with
      | zero => exact orbit_counter m v false (fun _ => true) tick id push g
      | succ t ih => simpa only [tick] using ih.step false
    obtain ⟨word, reached⟩ := path t
    exact ⟨word, reached.symm ▸ yes⟩

theorem ternary_mortal_iff_match :
    let w := weights b initial body
    IsMortal (separatedGenerator (Matrix.vecMulVec w.start₃ w.read₃) w.ternary) ↔
      Match (b+1) initial body := by
  dsimp only
  rw [mortal_adjoin_outer_iff]
  let v := fun g t => state b initial body g (2*t)
  have start : v [] 0 = (weights b initial body).start₃ := state_start ..
  constructor
  · rintro ⟨word, zero⟩
    obtain ⟨g, t, reached⟩ := sound_orbit _ v (fun a g t => by
      cases a with
      | none => exact ⟨_, _, ternary_tick b initial body g t⟩
      | some h => exact ⟨_, 0, ternary_push b initial body g t h⟩) word
    rw [bridgeScalar, ← start, reached] at zero
    exact decode ((state_read b initial body g (2*t)).mp zero)
  · intro m
    obtain ⟨g, _, yes⟩ := encode m
    have reached := orbit_counter (weights b initial body).ternary v none (some ∘ head)
      (ternary_tick b initial body) (· / 2) (fun gs x => by
        have eqn : 2*(x/2) + bit (head x) = x := by rw [bit_head]; omega
        simpa only [v, Function.comp_apply, eqn] using
          ternary_push b initial body gs (x/2) (head x)) g
    obtain ⟨word, path⟩ := reached
    exact ⟨word, by rw [bridgeScalar, ← start, path]; exact (state_read b initial body g 0).mpr yes⟩

theorem binary_mortal_iff_match :
    let w := weights b initial body
    IsMortal (separatedGenerator (Matrix.vecMulVec w.start₄ w.read₄) w.binary) ↔
      Match (b+1) initial body := by
  dsimp only
  rw [mortal_adjoin_outer_iff]
  let v := fun g t => split t (state b initial body g t)
  have start : v [] 0 = (weights b initial body).start₄ := split_start ..
  constructor
  · rintro ⟨word, zero⟩
    obtain ⟨g, t, reached⟩ := sound_orbit _ v (fun a g t => by
      cases a with
      | false => exact ⟨_, _, binary_tick b initial body g t⟩
      | true => exact ⟨_, 0, binary_push b initial body g t⟩) word
    rw [bridgeScalar, ← start, reached, split_read] at zero
    exact decode ((state_read b initial body g t).mp zero)
  · intro m
    obtain ⟨g, _, yes⟩ := encode m
    obtain ⟨word, path⟩ := orbit_counter (weights b initial body).binary v false (fun _ => true)
      (binary_tick b initial body) id (binary_push b initial body) g
    refine ⟨word, ?_⟩
    rw [bridgeScalar, ← start, path, split_read]
    exact (state_read b initial body g 0).mpr yes

end MatrixMortality.RationalBlock
