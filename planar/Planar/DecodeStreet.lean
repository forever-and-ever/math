import Planar.Settlement

/-!
# Decoding the three translations

The row stride can be used only on a highway. A unit column step needs
two neighboring sites, which exist only in an editing slot. A lane step
enters an enabled edge at its source and leaves it at its unique key.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

/-- A run of the original machine, ending at logical counter x and state q. -/
abbrev Run (start : Configuration Nat) (x q : Nat) :=
  Reaches (OneCounter.Step fixedProgram) start ⟨q, x⟩

/-- A machine configuration justified by a path to a street address.
In the middle of a crossing we remember the chosen edge; after leaving,
only its update and destination matter. -/
inductive Cursor (start : Configuration Nat) : Nat → Nat → Nat → Prop
  | reading {x l q : Nat} (high : l%4=0) (bound : q≤278) (run : Run start x q) :
      Cursor start x l (input q)
  | editing {x l c i y : Nat} {e : Edge Nat} (lane : l=8*i+1 ∨ l=8*i+2)
      (gate : Open x i e) (update : (job e.instruction).effect x y)
      (run : Run start y e.target) : Cursor start x l c
  | sealed {x l q y : Nat} {o : Job} (lane : l%4=0 ∨ l%8=3) (bound : q≤278)
      (update : o.effect x y) (run : Run start y q) : Cursor start x l (o.key q)

variable {start : Configuration Nat} {x l c y j d n m : Nat}

private theorem row (state : Cursor start x l c) (p : Site x l c) (q : Site x (l+4) c) :
    Cursor start x (l+4) c := by
  have high : l%4=0 := by have := p.lanes; have := q.lanes; omega
  cases state with
  | reading _ bound run => exact .reading (by omega) bound run
  | editing lane _ _ _ => omega
  | sealed _ bound update run => exact .sealed (.inl (by omega)) bound update run

private theorem column (state : Cursor start x l c) (p : Site x l c) (q : Site x l (c+1)) :
    Cursor start x l (c+1) := by
  have middle : l%8=2 := by
    by_contra wrong
    have := p.even wrong
    have := q.even wrong
    omega
  cases state with
  | reading high _ _ => omega
  | editing lane gate update run => exact .editing lane gate update run
  | sealed lane _ _ _ => omega

private theorem entry (h : l%4=0) (target : Site x (l+1) c) :
    ∃ i e, l=8*i ∧ Open x i e ∧ c=input e.source := by
  have hrow : l=8*(l/8) := by have := target.lanes; omega
  obtain ⟨e, gate, eq⟩ := target.enter (l/8) (by omega)
  exact ⟨_, e, hrow, gate, eq⟩

private theorem lane (state : Cursor start x l c) (p : Site x (l+1) c) :
    Cursor start x (l+1) c := by
  cases state with
  | reading high _ run =>
    obtain ⟨i, e, slot, gate, src⟩ := entry high p
    have srcEq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (Nat.add_left_cancel src)
    obtain ⟨y, exec⟩ := gate.enabled
    exact .editing (Or.inl (congrArg (·+1) slot)) gate (effect gate.mem exec)
      (.tail run ⟨e, gate.mem, srcEq.symm, rfl, exec⟩)
  | @editing _ i y e whereAt gate update run =>
    rcases whereAt with first | second
    · exact .editing (Or.inr (by omega)) gate update run
    · obtain ⟨other, idx, key⟩ := p.leave i (by omega)
      obtain rfl := Option.some.inj (idx.atRow.symm.trans gate.atRow)
      rw [key]
      exact .sealed (.inr (by omega)) (Network.program_bounds idx.mem).2.1 update run
  | @sealed q _ o atSlot bound update run =>
    rcases atSlot with high | last
    · obtain ⟨_, e, _, gate, src⟩ := entry high p
      have small := input_bound (Network.program_bounds gate.mem).1
      have large := key_bound o bound
      omega
    · exact .sealed (.inl (by omega)) bound update run

private theorem dispatch {o : Job} (state : Cursor start x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (act : o.applies n m) : Cursor start y j d := by
  obtain ⟨s, hs, slot, code, rfl, rfl, action⟩ := forced a p b q act
  cases state with
  | reading _ bound _ =>
    have small := input_bound bound
    have large := key_bound o hs
    omega
  | editing whereAt _ _ _ => omega
  | sealed _ bound update run =>
    obtain ⟨rfl, rfl⟩ := key_unique bound hs code
    obtain rfl := Job.unique update action
    exact .reading rfl hs run

private theorem advance (state : Cursor start x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (move : Move program.board n m) : Cursor start y j d := by
  cases move with
  | slide e _ eq =>
    obtain ⟨rfl, shift⟩ := slide_decode (e := e) a p b q eq
    cases e with
    | row => obtain ⟨rfl, rfl⟩ := shift; exact row state p q
    | lane => obtain ⟨rfl, rfl⟩ := shift; exact lane state q
    | column => obtain ⟨rfl, rfl⟩ := shift; exact column state p q
  | grow k => exact dispatch (o := .add k) state a p b q rfl
  | contract _ _ _ _ eq bill => exact dispatch state a p b q (move_cut eq bill)

private theorem track (run : Reaches program.Step n m)
    (source : Code n start.counter 0 (input start.state))
    (p : Site start.counter 0 (input start.state)) (bound : start.state ≤ 278) :
    ∃ x l c, Code m x l c ∧ Site x l c ∧ Cursor start x l c := by
  induction run with
  | refl => exact ⟨_, _, _, source, p, .reading rfl bound (.refl _)⟩
  | tail _ step ih =>
    obtain ⟨x, l, c, a, h, cursor⟩ := ih
    obtain ⟨op, y, j, d, b, q⟩ := step
    exact ⟨y, j, d, b, q, advance cursor a h b q op⟩

theorem decode {s t : Configuration Nat} (run : Reaches program.Step n m)
    (source : Code n s.counter 0 (input s.state)) (p : Site s.counter 0 (input s.state)) (hs : s.state ≤ 278)
    (target : Code m t.counter 0 (input t.state)) (q : Site t.counter 0 (input t.state)) (ht : t.state ≤ 278) :
    Reaches (OneCounter.Step fixedProgram) s t := by
  obtain ⟨x, l, c, a, site, cursor⟩ := track run source p hs
  obtain ⟨eq, atStart, col⟩ := a.unique site target q
  subst x
  cases cursor with
  | reading _ _ path =>
    have state := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (Nat.add_left_cancel col)
    rw [state] at path
    exact path
  | editing whereAt _ _ _ => omega
  | @sealed _ _ o _ bound _ _ =>
    have small := input_bound ht
    have large := key_bound o bound
    omega

end Planar.Street
