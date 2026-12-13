import Planar.Taps

/-! # Unrestricted products of the physical matrices -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section
variable {V : Type}

/-- A program with a list of state-specific operations. -/
structure Machine (V : Type) where
  /-- Finite choice relation. -/
  graph : Graph V
  /-- Additional matrices. -/
  ports : List (Tap V)

/-- Destination of the projective word problem. -/
structure Goal (V : Type) where
  /-- Requested control. -/
  state : V
  /-- Numerator of the destination stream. -/
  a : Int
  /-- Denominator of the destination stream. -/
  b : Int
  unit : ¬P ∣ b

namespace Machine

/-- No restrictions on their order are imposed. -/
def letters (m : Machine V) := Pipe.cut 0 :: Pipe.cut 1 :: m.graph.guess :: m.ports.map m.graph.tap

/-- Integer matrices of the machine, without the query. -/
def matrices (m : Machine V) := m.letters.map Pipe.mat

theorem nonsingular (m : Machine V) : ∀ a ∈ m.matrices, a.Nonsingular := by
  intro a h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  exact f.invertible

/-- Physical success within a budget. -/
inductive Hit (m : Machine V) (z : Goal V) : Nat → Vec2 → Prop
  | done {n v} (line : SameLine v (m.graph.point z.state z.a z.b)) : Hit m z n v
  | step {n k v f} (mem : f ∈ m.letters) (lt : k<n) (tail : Hit m z k (f.act v)) : Hit m z n v

/-- Physical success, with a freely chosen finite budget. -/
def Win (m : Machine V) (z : Goal V) (v : Vec2) := ∃ n, m.Hit z n v

variable {m : Machine V} {z : Goal V} {n : Nat} {v w : Vec2}

theorem Hit.transfer (run : m.Hit z n v) (eq : SameLine v w) : m.Hit z n w := by
  induction run generalizing w with
  | done line => exact .done (eq.symm.trans line)
  | step mem lt _ ih => exact .step mem lt (ih (Pipe.congruent _ eq))

theorem Win.transfer (run : m.Win z v) (eq : SameLine v w) : m.Win z w :=
  run.imp fun _ h => h.transfer eq

theorem Hit.localAt (run : m.Hit z n v) (nz : v.Nonzero) : LocalAt codingPrime v := by
  induction run with
  | done line => exact LocalAt.of_sameLine (m.graph.live _ _ z.unit) nz line
  | @step _ _ _ f _ _ _ ih => exact f.back nz (ih (f.nz nz))

theorem Win.step {f : Pipe} (mem : f ∈ m.letters) (run : m.Win z w)
    (eq : SameLine (f.act v) w) : m.Win z v := by
  obtain ⟨k,tail⟩ := run
  exact ⟨k+1,.step mem (Nat.lt_succ_self _) (tail.transfer eq.symm)⟩

theorem unrestricted :
    ProjectivelyReachable (m.matrices.map IntMatrix2.cast) v
      (m.graph.point z.state z.a z.b) ↔ m.Win z v := by
  constructor
  · rintro ⟨w,ok,line⟩
    obtain ⟨xs,over,rfl⟩ := lift_word (letters := m.letters) (f := Pipe.mat) ok
    clear ok
    induction xs generalizing v with
    | nil =>
      rw [List.map_nil,matrixWordProduct_nil,Matrix2.apply_identity] at line
      exact ⟨0,.done line⟩
    | cons f xs ih =>
      rw [List.map_cons,matrixWordProduct_cons,Matrix2.apply_mul] at line
      exact Win.step (over _ (List.mem_cons_self ..))
        (ih (fun _ h => over _ (List.mem_cons_of_mem _ h)) line) (.refl _)
  · rintro ⟨n,run⟩
    induction run with
    | done line =>
      exact ⟨[],wordOver_nil _,by rw [matrixWordProduct_nil,Matrix2.apply_identity]; exact line⟩
    | @step _ _ v f mem _ _ ih =>
      obtain ⟨xs,ok,line⟩ := ih
      have member : f.mat.cast ∈ m.matrices.map IntMatrix2.cast :=
        List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,rfl⟩
      exact ⟨_::xs,wordOver_cons member ok,by rw [matrixWordProduct_cons,Matrix2.apply_mul]; exact line⟩

theorem bit {d : Int} (b : Bit d) : Pipe.cut d ∈ m.letters := by
  rcases b with rfl|rfl <;> simp [letters]

theorem tap {p : Tap V} (mem : p ∈ m.ports) : m.graph.tap p ∈ m.letters :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)))

theorem guess : m.graph.guess ∈ m.letters := by simp [letters]

/-- At an integral point we can recover the guard of the first operation. -/
theorem Hit.inspect {x y : Int} (hy : ¬P ∣ y) (run : m.Hit z n (integerVector x y)) :
    (m.graph.Header z.state x y ∧ SameLine (integerVector x y)
      (m.graph.point z.state z.a z.b)) ∨
    (∃ p ∈ m.ports, m.graph.Header p.src x y ∧ ∃ k<n,
      m.Hit z k ((m.graph.tap p).act (integerVector x y))) ∨
    (P^m.graph.reach ∣ x ∧ ∃ k<n, m.Hit z k (m.graph.guess.act (integerVector x y))) ∨
    ∃ d, Bit d ∧ P ∣ x-d*y ∧ ∃ k<n, m.Hit z k ((Pipe.cut d).act (integerVector x y)) := by
  have nz := (local_integerVector (numerator := x) hy).1
  cases run with
  | done line => exact .inl ⟨m.graph.match_point z.unit line,line⟩
  | @step _ k _ f mem lt tail =>
    have ok := tail.localAt (f.nz nz)
    have ordinary {d : Int} (eq : f=Pipe.cut d) :
        P ∣ x-d*y ∧ ∃ r<n, m.Hit z r ((Pipe.cut d).act (integerVector x y)) := by
      subst f
      exact ⟨(deletion_local_iff_dvd codingPrime_isPrime d nz hy (.refl _)).mp ok,k,lt,tail⟩
    simp only [letters,List.mem_cons,List.mem_map] at mem
    rcases mem with h|h|rfl|⟨p,member,rfl⟩
    · exact .inr (.inr (.inr ⟨0,.inl rfl,ordinary h⟩))
    · exact .inr (.inr (.inr ⟨1,.inr rfl,ordinary h⟩))
    · exact .inr (.inr (.inl ⟨m.graph.guess_guard hy ok,k,lt,tail⟩))
    · exact .inr (.inl ⟨p,member,m.graph.tap_header _ hy ok,k,lt,tail⟩)

end Machine
end
end Planar.Prism
