import Planar.Pipe

/-!
# Parsing unrestricted products

Each local rule has two obligations. Soundness must not increase the length
of a witness, so it can be used under induction on a word. Completeness only
needs to supply some word; a scan may take arbitrarily many letters.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- A continuation, with separate unbounded and bounded witness predicates. -/
structure Flow where
  /-- Some word succeeds. -/
  succeeds : Prop
  /-- A word of at most the indicated length succeeds. -/
  within : Nat → Prop

namespace Flow

/-- Replacing a prefix by its exits never lengthens the remaining word.
Every success from an exit can conversely be prefixed. -/
def Routes (a b : Flow) : Prop :=
  (∀ n, a.within n → b.within n) ∧ (b.succeeds → a.succeeds)

/-- Direction of sound decoding, from a prefix to its possible continuations. -/
infix:50 " ⤳ " => Routes

variable {a b c : Flow}

theorem refl (a : Flow) : a ⤳ a := ⟨fun _ h => h, id⟩

theorem Routes.thenDo (f : a ⤳ b) (g : b ⤳ c) : a ⤳ c :=
  ⟨fun n h => g.1 n (f.1 n h), fun h => f.2 (g.2 h)⟩

instance : Trans Routes Routes Routes := ⟨Routes.thenDo⟩

/-- No continuation. -/
def dead : Flow := ⟨False, fun _ => False⟩

/-- Either continuation is available. -/
def fork (a b : Flow) : Flow := ⟨a.succeeds ∨ b.succeeds, fun n => a.within n ∨ b.within n⟩

/-- Grant a continuation only if the guard holds. -/
def check (p : Prop) (a : Flow) : Flow := ⟨p ∧ a.succeeds, fun n => p ∧ a.within n⟩

theorem failed {p : Prop} (h : ¬p) (a : Flow) : check p a = dead := by
  simp [check, dead, h]

theorem passed {p : Prop} (h : p) (a : Flow) : check p a = a := by
  simp [check, h]

theorem Routes.fork {d : Flow} (f : a ⤳ b) (g : c ⤳ d) : Flow.fork a c ⤳ Flow.fork b d :=
  ⟨fun n h => Or.imp (f.1 n) (g.1 n) h, Or.imp f.2 g.2⟩

theorem Routes.reject (f : a ⤳ dead) (h : ¬b.succeeds) : a ⤳ b :=
  ⟨fun n w => False.elim (f.1 n w), fun w => False.elim (h w)⟩

end Flow

/-- A fixed alphabet of integer matrices, indexed by mnemonic letters. -/
structure Deck (α : Type) where
  /-- Exactly the permitted names. -/
  letters : List α
  /-- First digit checked by each generator. -/
  guard : α → Int
  /-- Remaining factors of each generator. -/
  tail : α → Pipe

variable {α : Type}

namespace Deck

/-- Physical generator, with the first deletion explicit. -/
def tile (d : Deck α) (a : α) := (Pipe.cut (d.guard a)).chain (d.tail a)

/-- The fixed nonsingular part of the mortality instance. -/
def matrices (d : Deck α) := d.letters.map fun a => (d.tile a).mat

theorem nonsingular (d : Deck α) : ∀ m ∈ d.matrices, m.Nonsingular := by
  intro m hm
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
  exact (d.tile a).invertible

/-- All options consistent with an observed residue. -/
def choices (d : Deck α) (g : Int) := d.letters.filter fun a => decide (P ∣ g-d.guard a)

end Deck

/-- A query to a fixed alphabet, with the terminating residue distinguished. -/
structure Reader (α : Type) where
  /-- Permitted generators. -/
  deck : Deck α
  /-- Desired line. -/
  goal : Vec2
  /-- First digit of the desired line. -/
  stop : Int
  marked : Sees goal stop

namespace Reader
open Flow
variable (r : Reader α)

/-- Run a list of letters in application order. -/
def play (xs : List α) := (matrixWordProduct (xs.map fun a => (r.deck.tile a).mat.cast)).apply

theorem play_cons (a : α) (xs : List α) (v : Vec2) :
    r.play (a::xs) v = r.play xs ((r.deck.tile a).act v) := by
  simp only [play, List.map_cons, matrixWordProduct_cons, Matrix2.apply_mul, Pipe.act]

theorem play_nil (v : Vec2) : r.play [] v = v := by
  simp [play, Matrix2.apply, Matrix2.identity]

theorem play_congruent (xs : List α) {v w : Vec2} (eq : SameLine v w) :
    SameLine (r.play xs v) (r.play xs w) := eq.apply _

/-- A physical word of bounded length reaches the goal. -/
def Hit (n : Nat) (v : Vec2) : Prop :=
  ∃ xs : List α, WordOver r.deck.letters xs ∧ xs.length ≤ n ∧ SameLine (r.play xs v) r.goal

/-- The continuation given by arbitrary physical products. -/
def atLine (v : Vec2) : Flow := ⟨∃ n, r.Hit n v, fun n => r.Hit n v⟩

theorem reachable (v : Vec2) :
    ProjectivelyReachable (r.deck.matrices.map IntMatrix2.cast) v r.goal ↔
      (r.atLine v).succeeds := by
  constructor
  · rintro ⟨w, over, act⟩
    obtain ⟨xs, ok, rfl⟩ := lift_word (letters := r.deck.letters)
      (f := fun a => (r.deck.tile a).mat) over
    exact ⟨xs.length, xs, ok, le_rfl, act⟩
  · rintro ⟨_, xs, ok, _, act⟩
    refine ⟨xs.map (fun a => (r.deck.tile a).mat.cast), ?_, act⟩
    intro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, ok a ha, rfl⟩, rfl⟩

variable {r} {v w : Vec2} {g : Int} {a : α} {n : Nat}

theorem Hit.transfer (h : r.Hit n v) (eq : SameLine v w) : r.Hit n w := by
  obtain ⟨xs, ok, bound, act⟩ := h
  exact ⟨xs, ok, bound, (r.play_congruent xs eq.symm).trans act⟩

theorem Hit.live (h : r.Hit n v) (nz : v.Nonzero) : LocalAt codingPrime v := by
  obtain ⟨xs, ok, bound, act⟩ := h
  clear ok bound
  induction xs generalizing v with
  | nil =>
    rw [play_nil] at act
    exact LocalAt.of_sameLine r.marked.live nz act
  | cons a xs ih =>
    rw [play_cons] at act
    exact (r.deck.tile a).back nz (ih ((r.deck.tile a).nz nz) act)

theorem Hit.peel (h : r.Hit n v) (s : Sees v g) :
    SameLine v r.goal ∨ ∃ a ∈ r.deck.choices g, ∃ m < n, r.Hit m ((r.deck.tile a).act v) := by
  obtain ⟨xs, ok, bound, act⟩ := h
  cases xs with
  | nil => exact .inl (by simpa [play_nil] using act)
  | cons a xs =>
    rw [play_cons] at act
    have kept : r.Hit xs.length ((r.deck.tile a).act v) :=
      ⟨xs, fun b hb => ok b (List.mem_cons_of_mem _ hb), le_rfl, act⟩
    have live := kept.live ((r.deck.tile a).nz s.live.1)
    rw [Deck.tile, Pipe.chain_act] at live
    have residue := s.cut.mp ((r.deck.tail a).back ((Pipe.cut _).nz s.live.1) live)
    exact .inr ⟨a, List.mem_filter.mpr ⟨ok _ List.mem_cons_self, decide_eq_true residue⟩, xs.length, bound, kept⟩

theorem Hit.next (h : r.Hit n v) (s : Sees v g) (away : ¬P ∣ g-r.stop) :
    ∃ a ∈ r.deck.choices g, ∃ m < n, r.Hit m ((r.deck.tile a).act v) := by
  refine (h.peel s).resolve_left fun same => away ?_
  have t := r.marked.same same
  exact s.cut.mp (t.cut.mpr (by rw [sub_self]; exact dvd_zero _))

theorem accept {r : Reader α} (h : SameLine v r.goal) : (r.atLine v).succeeds :=
  ⟨0, [], wordOver_nil _, le_rfl, by simpa only [play_nil] using h⟩

theorem prepend (ha : a ∈ r.deck.letters) (act : SameLine ((r.deck.tile a).act v) w)
    (win : (r.atLine w).succeeds) : (r.atLine v).succeeds := by
  obtain ⟨n, xs, ok, bound, line⟩ := win
  refine ⟨n+1, a::xs, wordOver_cons ha ok, Nat.succ_le_succ bound, ?_⟩
  rw [play_cons]
  exact (r.play_congruent xs act).trans line

theorem same (r : Reader α) (eq : SameLine v w) : r.atLine v ⤳ r.atLine w :=
  ⟨fun _ h => Hit.transfer h eq, fun ⟨n, h⟩ => ⟨n, Hit.transfer h eq.symm⟩⟩

theorem wrong (s : Sees v g) (away : ¬P ∣ g-r.stop) (miss : r.deck.choices g = []) :
    r.atLine v ⤳ dead := by
  refine ⟨fun _ h => ?_, False.elim⟩
  obtain ⟨a, ha, _⟩ := Hit.next h s away
  simp [miss] at ha

theorem single (s : Sees v g) (away : ¬P ∣ g-r.stop) (one : r.deck.choices g = [a])
    (act : SameLine ((r.deck.tile a).act v) w) : r.atLine v ⤳ r.atLine w := by
  have ha : a ∈ r.deck.choices g := by simp [one]
  refine ⟨fun n h => ?_, prepend (List.mem_filter.mp ha).1 act⟩
  obtain ⟨b, hb, m, lt, next⟩ := Hit.next h s away
  obtain rfl : b = a := by simpa [one] using hb
  obtain ⟨xs, ok, bound, endAt⟩ := next.transfer act
  exact ⟨xs, ok, bound.trans lt.le, endAt⟩

theorem double {b : α} {u : Vec2} (s : Sees v g) (away : ¬P ∣ g-r.stop)
    (two : r.deck.choices g = [a, b])
    (first : SameLine ((r.deck.tile a).act v) w)
    (second : SameLine ((r.deck.tile b).act v) u) :
    r.atLine v ⤳ fork (r.atLine w) (r.atLine u) := by
  have ha : a ∈ r.deck.choices g := by simp [two]
  have hb : b ∈ r.deck.choices g := by simp [two]
  refine ⟨fun n h => ?_, (fun win => Or.elim win (prepend (List.mem_filter.mp ha).1 first)
    (prepend (List.mem_filter.mp hb).1 second))⟩
  obtain ⟨x, hx, m, lt, next⟩ := Hit.next h s away
  rcases (show x = a ∨ x = b by simpa [two] using hx) with rfl | rfl
  · obtain ⟨xs, ok, bound, endAt⟩ := next.transfer first
    exact .inl ⟨xs, ok, bound.trans lt.le, endAt⟩
  · obtain ⟨xs, ok, bound, endAt⟩ := next.transfer second
    exact .inr ⟨xs, ok, bound.trans lt.le, endAt⟩

end Reader
end Planar.Sieve
