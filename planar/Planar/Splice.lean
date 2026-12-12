import Planar.WordPath

/-! A matrix absorbs its forced neighbor at each routine entrance and exit. -/

namespace Planar.Splice
open Mortality Mortality.Compiler FixedAllocation Tape Small Store
open Planar.Network (A ariths play)
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

/-- Forced first letter of an arithmetic call. -/
def first (a : A) := PrefixGuessModule.startContinue a.input (privatePhase a.idx (match a with
  | .half | .third => 0 | .two => 3 | .three => 2))

/-- Arithmetic core of an operation, if it uses one. -/
def core : Store.O → Option A
  | .half => some .half | .third => some .third
  | .two => some .two | .three => some .three | _ => none

/-- First old generator following a dispatch exit. -/
def front (o : Store.O) : Small.Atom := match core o with | some a => .op a (first a) | none => .start

/-- Generators left after eliminating forced routine entrances and returns. -/
def keep : Small.Atom → Bool | .op a l => l.sourcePhase != a.input | .back _ | .start => false | _ => true

/-- The old generators whose product constitutes a fused generator. -/
def parts (x : Small.Atom) : List Small.Atom := match x with
  | .exitOp o => [x,front o]
  | .op a l => if l.targetPhase=a.output then [x,.back a] else [x]
  | .finish => [x,.back .two]
  | _ => [x]

/-- Finite list of fused generator names. -/
def alphabet := Small.basis.filter keep
/-- Physical templates inside one fused matrix. -/
def word (a : Small.Atom) := Small.expand (parts a)
/-- Fixed integer matrices after boundary fusion. -/
def matrices := alphabet.map (blockMatrix ∘ word)
theorem count : matrices.length+1=112 := by decide

/-- Permitted name before choosing a representative for shared readers. -/
def Allowed (a : Small.Atom) := Small.valid a ∧ keep a=true

/-- An old word factors into whole fused generators. -/
def Spells (raw : List Small.Atom) := ∃ xs : List Small.Atom, (∀ a∈xs, Allowed a) ∧ xs.flatMap parts=raw

theorem token {x : Small.Atom} (ok : Allowed x) : Spells (parts x) := ⟨[x],by simpa using ok,by simp⟩
theorem Spells.nil : Spells [] := ⟨[],by simp,rfl⟩
theorem Spells.append {a b : List Small.Atom} (x : Spells a) (y : Spells b) : Spells (a++b) := by
  obtain ⟨xs,hx,rfl⟩ := x
  obtain ⟨ys,hy,rfl⟩ := y
  exact ⟨xs++ys,fun l hl => (List.mem_append.mp hl).elim (hx l) (hy l),by simp⟩

theorem repeats {x : Small.Atom} (h : Spells [x]) (n : Nat) : Spells (List.replicate n x) := by
  induction n with | zero => exact .nil | succ n ih => exact h.append ih

theorem reader_spells {w : List Small.Atom} (over : ∀ a∈w, readerOnly a) : Spells w := by
  induction w with
  | nil => exact .nil
  | cons a w ih =>
    have h := over a List.mem_cons_self
    have tail := ih (fun z hz => over z (List.mem_cons_of_mem _ hz))
    cases a <;> try exact False.elim h
    case rom r p => exact (token (x := .rom r p) ⟨h,rfl⟩).append tail

private theorem facts (a : A) :
    a.input≠a.output ∧ (first a).targetPhase≠a.output ∧ ∀ l∈a.locals,
      l.targetPhase≠a.input ∧ l.sourcePhase≠a.output ∧ (l.sourcePhase=a.input → l=first a) := by
  cases a <;> decide

private theorem cut {l : PhysicalTemplate} {w : Block} {s t : Nat} (h : travel (l::w) s=some t) :
    l.sourcePhase=s ∧ travel w l.targetPhase=some t := by
  by_cases hs : l.sourcePhase=s <;> simp [travel,hs] at h ⊢; exact h

private theorem inner (a : A) {s : Nat} {w : Block} (hs : s≠a.input) (ht : s≠a.output)
    (over : WordOver a.locals w) (route : travel w s=some a.output) :
    Spells (w.map (.op a)++[.back a]) := by
  induction w generalizing s with
  | nil => exact False.elim (ht (Option.some.inj route))
  | cons l ls ih =>
    obtain ⟨src,after⟩ := cut route
    have ok := over l List.mem_cons_self
    have more := fun z hz => over z (List.mem_cons_of_mem _ hz)
    have allowed : Allowed (.op a l) := ⟨ok,by simpa [keep,src] using hs⟩
    by_cases final : l.targetPhase=a.output
    · cases ls with
      | nil => simpa [parts,final] using token allowed
      | cons z zs => exact False.elim (((facts a).2.2 z (more z List.mem_cons_self)).2.1 ((cut after).1.trans final))
    · have single : Spells [.op a l] := by simpa [parts,final] using token allowed
      exact single.append (ih ((facts a).2.2 l ok).1 final more after)

theorem routine (o : Store.O) (a : A) (tag : core o=some a) {w : Block}
    (over : WordOver a.locals w) (route : travel w a.input=some a.output) :
    Spells ([Small.Atom.exitOp o] ++ w.map (.op a) ++ [.back a]) := by
  cases w with
  | nil => exact False.elim ((facts a).1 (Option.some.inj route))
  | cons l ls =>
    obtain ⟨src,after⟩ := cut route
    have ok := over l List.mem_cons_self
    have lFirst := ((facts a).2.2 l ok).2.2 src
    obtain rfl := lFirst
    have head : Spells [.exitOp o,.op a (first a)] := by
      simpa [parts,front,tag] using token (x := .exitOp o) ⟨trivial,rfl⟩
    exact head.append (inner a ((facts a).2.2 _ ok).1 (facts a).2.1
      (fun z hz => over z (List.mem_cons_of_mem _ hz)) after)

theorem valid_parts (a : Small.Atom) (ha : Small.valid a) : ∀ z∈parts a, Small.valid z := by
  have check : ∀ x∈Small.list, ∀ y∈parts x,y∈Small.list := by decide
  exact fun z hz => (Small.valid_iff z).2 (check a ((Small.valid_iff a).1 ha) z hz)

theorem realization (a : Small.Atom) (ha : Allowed a) :
    ∃ b ∈ alphabet, word b=word a := by
  have mem := Small.in_basis ((Small.valid_iff a).1 ha.1)
  refine ⟨Small.representative a,List.mem_filter.mpr ⟨mem,?_⟩,?_⟩
  · cases a <;> exact ha.2
  · cases a <;> try rfl
    case rom r p =>
      change Small.expand [Small.representative (.rom r p)] = Small.expand [.rom r p]
      simp only [Small.expand,List.flatMap_cons,List.flatMap_nil,List.append_nil,Small.representative_word]

end Planar.Splice
