import MatrixMortality.Undecidability.TwoTagSource

/-!
# An indexed queue

At ordinal k replace the first symbol a by appending f k a to the tail.
The index counts deletions, not the current length. Processing a whole
generation is exactly the concatenation of all its indexed outputs.
-/

namespace MatrixMortality.Echo
open Undecidability

variable {α : Type*}

/-- An indexed queue rule. -/
abbrev Rule (α : Type*) := ℕ → α → List α

/-- The outputs of a consecutive batch. -/
def batch {β : Type*} (f : ℕ → α → List β) : ℕ → List α → List β
  | _, [] => []
  | k, a :: q => f k a ++ batch f (k+1) q

/-- The queue becomes empty after exactly n more deletions. -/
inductive Drains (f : Rule α) : ℕ → List α → ℕ → Prop
  | nil (k : ℕ) : Drains f k [] 0
  | cons {k n : ℕ} {a : α} {q : List α} :
      Drains f (k+1) (q ++ f k a) n → Drains f k (a :: q) (n+1)

/-- Termination at a given initial ordinal. -/
def Ends (f : Rule α) (k : ℕ) (q : List α) := ∃ n, Drains f k q n

variable {f : Rule α} {k n : ℕ} {a : α} {q : List α}

theorem Drains.cons_iff : Drains f k (a :: q) n ↔
    ∃ m, n=m+1 ∧ Drains f (k+1) (q ++ f k a) m := by
  constructor
  · intro run
    cases run with
    | cons step => exact ⟨_,rfl,step⟩
  · rintro ⟨_,rfl,step⟩
    exact .cons step

theorem Drains.chunk (p : List α) : Drains f k (p ++ q) n ↔
    ∃ m, n=m+p.length ∧ Drains f (k+p.length) (q ++ batch f k p) m := by
  induction p generalizing k n q with
  | nil => simp [batch]
  | cons a p ih =>
    rw [List.cons_append, cons_iff]
    simp only [List.append_assoc, ih, batch, List.length_cons, Nat.add_assoc]
    constructor
    · rintro ⟨l,rfl,m,rfl,run⟩
      exact ⟨m, rfl, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run⟩
    · rintro ⟨m,rfl,run⟩
      exact ⟨m+p.length, by omega, m, rfl, by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using run⟩

theorem Drains.round : Drains f k q n ↔
    ∃ m, n=m+q.length ∧ Drains f (k+q.length) (batch f k q) m := by
  simpa using (Drains.chunk (q := []) (f := f) (k := k) (n := n) q)

theorem Ends.round : Ends f k q ↔ Ends f (k+q.length) (batch f k q) := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨m,_,step⟩ := Drains.round.mp h
    exact ⟨m,step⟩
  · rintro ⟨m,h⟩
    exact ⟨m+q.length, Drains.round.mpr ⟨m,rfl,h⟩⟩

/-- The index of a symbol matters only through its parity. -/
abbrev Beat (α : Type*) := α → Bool → List α

/-- The low bit of a deletion ordinal. -/
def offbeat (k : ℕ) := decide (k%2=1)

/-- The letter being read sees its own phase. -/
def direct (p : Beat α) : Rule α := fun i a => p a (offbeat i)

/-- A two-tag queue read one letter at a time. The halt label stops producing. -/
noncomputable def strokes {d : ℕ} (s : TwoTag d) (halt : Fin d) : Beat (Fin d) :=
  fun x odd => if odd || x == halt then [] else s.production x

variable {d : ℕ} {s : TwoTag d} {halt : Fin d}

private theorem sound {w : List (Fin d)} (even : k%2=0)
    (run : Drains (direct (strokes s halt)) k w n) :
    TagHaltsFrom 2 s.production w ∨ s.CanReachHead w halt := by
  induction n using Nat.strong_induction_on generalizing k w with
  | h n ih =>
    match w with
    | [] => exact .inl (.stop (by simp))
    | [x] => exact .inl (.stop (by simp))
    | x :: y :: tail =>
      by_cases last : x=halt
      · subst x
        exact .inr ⟨_,.refl⟩
      obtain ⟨m,rfl,hx⟩ := Drains.cons_iff.mp run
      obtain ⟨j,rfl,hy⟩ := Drains.cons_iff.mp hx
      have odd : (k+1)%2=1 := by omega
      have next : Drains (direct (strokes s halt)) (k+1+1) (tail ++ s.production x) j := by
        simpa [direct,strokes,offbeat,even,odd,last] using hy
      have step := s.step_cons_cons x y tail
      rcases ih j (by omega) (by omega : (k+1+1)%2=0) next with halts | ⟨z,seen⟩
      · exact .inl (.step step halts)
      · exact .inr ⟨z,.head step seen⟩

private theorem complete {w : List (Fin d)}
    (run : s.HeadAvoidingReaches halt w [halt]) :
    Ends (direct (strokes s halt)) 0 w := by
  suffices ∀ k : ℕ, k%2=0 → Ends (direct (strokes s halt)) k w from this 0 rfl
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro k _
    exact ⟨1,.cons (by simp [direct,strokes]; exact .nil _)⟩
  | head step _ ih =>
    intro k even
    obtain ⟨x,y,tail,ok,rfl,rfl⟩ := (s.avoidingStep_iff _ _ _).mp step
    have odd : (k+1)%2=1 := by omega
    obtain ⟨m,next⟩ := ih (k+1+1) (by omega)
    refine ⟨m+1+1,.cons (.cons ?_)⟩
    simpa [direct,strokes,offbeat,even,odd,ok] using next

theorem twoTag_iff {ι : Type*} [Primcodable ι] {accepts : ι → Prop}
    (src : TwoTagSource ι accepts) (i : ι) :
    Ends (direct (strokes src.system src.haltLabel)) 0 (src.input i) ↔ accepts i := by
  refine ⟨fun ⟨_,h⟩ => ?_, fun h => complete (src.accepts_implies_avoidingHalt i h)⟩
  exact (sound rfl h).elim (src.accepts_of_tagTermination i) (src.accepts_of_haltHead i)

end MatrixMortality.Echo
