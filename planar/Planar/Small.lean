import Planar.StoreComplete
import Planar.Arithmetic

/-! Fixed integer-matrix alphabet and phase separation for the table interpreter. -/

namespace Planar.Small
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
open Mortality Mortality.OneCounter Mortality.Compiler FixedAllocation
open Planar.Tape Planar.ROM
open Planar.Store
open Planar.Network (A ariths indexed supported input_zone output_zone private_zone point_nz play)

/-- Boundary phase of an address mode. -/
def phase : Mode → Nat | .high => Network.root | .low => 1100

/-- Physical entry phase for a selected routine. -/
def O.input : Store.O → Nat
  | .half => A.half.input | .third => A.third.input | .two => A.two.input | .three => A.three.input
  | .hold | .advance => Network.growSource

/-- Phase at which the residue filter hands off. -/
def dest (r : R) := match r with | .call o => Small.O.input o | _ => phase r.dst

/-- Concrete table, phases and fee of a transition. -/
def gate (r : R) : Gate :=
  ⟨r.mask,phase r.src,2000,2020,dest r,r.fee⟩

/-- Common phase of the arithmetic selector. -/
def dispatch := 1300
/-- Transitions requiring the programmable table. -/
def slowRules := [R.high,.choose,.low,.seal]
/-- Number of zeros preceding the selected dispatch marker. -/
def tailZeros (o : Store.O) := o.residue-1
theorem tail_pos (o : Store.O) : 0<tailZeros o := by cases o <;> decide

/-- Scan suffix and fixed subtraction yielding the selected arithmetic input. -/
def exitWord (o : Store.O) : Block :=
  List.replicate (tailZeros o) (letter dispatch dispatch 0 0 0) ++ [letter dispatch (O.input o) 1 0 0] ++
    List.replicate o.fee (letter (O.input o) (O.input o) 0 1 (-1))

/-- Matrix generator of the table interpreter. -/
inductive Atom
  | rom (r : R) (p : Pass)
  | op (a : A) (l : PhysicalTemplate)
  | select | turn | exitOp (o : Store.O)
  | back (a : A)
  | start | loop | finish
  deriving DecidableEq

/-- Finite collection of admissible generators. -/
def list : List Atom := slowRules.flatMap (fun r => symbols.map (.rom r)) ++
  ariths.flatMap (fun a => a.locals.map (.op a)) ++ ariths.map .back ++ [.start,.loop,.finish,.select,.turn] ++ ops.map .exitOp

/-- Physical letters multiplied into one integer matrix. -/
def Atom.word : Atom → Block
  | .rom r p => (gate r).word p
  | .select => [letter (phase .high) dispatch 0 0 0]
  | .turn => List.replicate Q (letter dispatch dispatch 0 0 0)
  | .exitOp o => exitWord o
  | .op _ l => [l]
  | .back a => (Network.Atom.back a).word
  | .start => [letter Network.growSource Network.growScan 0 (1-P^(2*C+1)) 0]
  | .loop => Network.Atom.growLoop.word
  | .finish => Network.Atom.growEnd.word

/-- Owner of a delimiter, or the common ordinary reader. -/
def Pass.owner (r : R) : Cat → R | .last => r | _ => .high
/-- Instructions whose matrix depends on the selected table. -/
def personal : Pass → Bool | .enter | .leave | .zero .last | .sync .last _ => true | _ => false

/-- Canonical name of a matrix shared by several readers. -/
def representative : Atom → Atom
  | .rom r p => .rom (if personal p then r else .high) p | a => a

/-- One name per shared reader instruction; private instructions are retained. -/
def basis := list.filter fun a => a=representative a
/-- Fixed nonsingular integer matrices of the table interpreter. -/
def matrices := basis.map (blockMatrix ∘ Atom.word)

set_option maxRecDepth 100000 in
theorem count : matrices.length+1=121 := by decide

theorem representative_word (a : Atom) : (representative a).word=a.word := by
  cases a with
  | rom r p =>
    cases p with
    | zero c => cases c <;> simp [representative,personal,Atom.word,Gate.word,Gate.hd,gate,Mask.read,Mask.code,Mask.offset]
    | sync c b => cases c <;> simp [representative,personal,Atom.word,Gate.word,Gate.hd,gate,Mask.read,Mask.code,Mask.offset]
    | enter | accept | leave => rfl
  | _ => rfl

theorem in_basis {a : Atom} (h : a∈list) : representative a ∈ basis := by
  have finite : ∀ x ∈list, representative x ∈basis := by decide
  exact finite a h

/-- Structural admission predicate for generator names. -/
def valid : Atom → Prop
  | .rom r p => r∈slowRules ∧ p ∈ symbols
  | .op a l => l ∈ a.locals
  | _ => True

theorem valid_iff (x : Atom) : valid x ↔ x ∈ list := by
  have ha (a : A) : a ∈ ariths := by cases a <;> decide
  have ho (o : Store.O) : o ∈ ops := by cases o <;> decide
  cases x <;> simp [valid,list,List.mem_flatMap,List.mem_map,ha,ho]

/-- Ownership of a phase in the interpreter. -/
inductive Role | bound (m : Mode) | inspect (r : R) | sync (r : R) | arith (a : A)
  | dispatching | returnTo (a : A) | grow | growing | unused
  deriving DecidableEq

/-- Decode the owner of a physical phase. -/
def role (q : Nat) : Role :=
  if q=dispatch then .dispatching else
  if q=phase .low then .bound .low else
  if q=2000 then .inspect .high else
  if let some r := rules.find? (fun r => q=2000+r.color) then .inspect r else
  if q=2020 then .sync .high else
  if let some r := rules.find? (fun r => q=2020+r.color) then .sync r else
  match Network.zone q with
  | .ready => .bound .high | .active a => .arith a | .returned a => .returnTo a
  | .grow => .grow | .growing => .growing | _ => .unused

/-- Expected owner at the start of a filter instruction. -/
def Pass.role (r : R) : ROM.Pass → Role
  | .enter => .bound r.src | .zero c => .inspect (Pass.owner r c) | .accept => .inspect .high
  | .sync c _ => .sync (Pass.owner r c) | .leave => .sync r

/-- Expected phase owner for a generator. -/
def Atom.role : Atom → Role
  | .select => .bound .high | .turn | .exitOp _ => .dispatching
  | .rom r p => Small.Pass.role r p | .op a _ => .arith a | .back a => .returnTo a
  | .start => .grow | .loop | .finish => .growing

/-- Actual source phase of the first underlying letter. -/
def Atom.src : Atom → Nat
  | .select => phase .high | .turn | .exitOp _ => dispatch
  | .rom r p => (gate r).virtualSrc p | .op _ l => l.sourcePhase | .back a => a.output
  | .start => Network.growSource | .loop | .finish => Network.growScan

/-- Required low digit of the source point. -/
def Atom.digit : Atom → Int
  | .select | .turn | .exitOp _ => 0
  | .rom _ p => ROM.low p | .op _ l => l.digit | .back _ | .start | .loop => 0 | .finish => 1

set_option maxRecDepth 100000 in
theorem layout {x : Atom} (ok : valid x) : role x.src=x.role ∧ x.src<totalPhaseCount := by
  have check : list.all (fun a => role a.src==a.role && decide (a.src<totalPhaseCount)) = true := by decide
  simpa using List.all_eq_true.mp check x ((valid_iff x).1 ok)

theorem phase_ok (m : Mode) : role (phase m)=.bound m ∧ phase m<totalPhaseCount := by cases m <;> decide
theorem g_ok (r : R) (c : Cat) : role ((gate r).test+r.mask.offset c)=.inspect (Pass.owner r c) ∧
    role ((gate r).sync+r.mask.offset c)=.sync (Pass.owner r c) ∧
    (gate r).test+r.mask.offset c<totalPhaseCount ∧ (gate r).sync+r.mask.offset c<totalPhaseCount ∧
    (gate r).dst<totalPhaseCount := by
  cases c <;> cases r <;> first | decide | (rename_i o;cases o <;> decide)

theorem ai (a : A) : role a.input=.arith a ∧ a.input<totalPhaseCount := by cases a <;> decide
theorem ao (a : A) : role a.output=.returnTo a ∧ a.output<totalPhaseCount := by cases a <;> decide

/-- Concatenate the physical words of a generator sequence. -/
def expand (w : List Atom) : Block := w.flatMap Atom.word

/-- Admissible word with an integral run to a unary goal. -/
structure Trace (w : List Atom) (s : Vec2) (goal : Nat) : Prop where
  ok : ∀ x ∈ w, valid x
  live : Network.Live (expand w) s (point (phase .high) goal goal)

theorem Trace.peel {a : Atom} {w : List Atom} {s t : Vec2} {g : Nat} (h : Trace (a::w) s g)
    (act : SameLine (play a.word s) t) (nz : t.Nonzero) : Trace w t g :=
  ⟨fun l hl => h.ok l (List.mem_cons_of_mem _ hl),
    h.live.rest (b := a.word) (r := expand w) act nz⟩

theorem head_guard {a : Atom} {w : List Atom} {v : Vec2} (ok : valid a)
    (survive : AllStatesLocal codingPrime (expand (a::w)) v) : InPhaseAt codingPrime a.src a.digit v := by
  cases a with
  | rom r p => exact gate_guard (gate r) p survive
  | op a l => exact Network.start_tag (AllocationProperties.listedLetter_guard
      (AllocationProperties.edgeLetter_listed (indexed a) (retain_sub (supported a) ok))).2.2 survive
  | select | turn => exact Network.start_tag (by simp [ReservedDigit,letter]) survive
  | exitOp o =>
    have pos := tail_pos o
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    change AllStatesLocal codingPrime (exitWord o ++ expand w) v at survive
    simp only [exitWord,hk,List.replicate_succ,List.cons_append] at survive
    exact Network.start_tag (by simp [ReservedDigit,letter]) survive
  | back a | start | loop | finish => exact Network.start_tag (by simp [ReservedDigit,letter]) survive

theorem Trace.matching {a : Atom} {w : List Atom} {v : Vec2} {g q : Nat} {d : Int}
    (p : Trace (a::w) v g) (hq : q<totalPhaseCount) (tag : InPhaseAt codingPrime q d v) :
    role q=a.role ∧ d=a.digit := by
  have ok := p.ok a List.mem_cons_self
  have match' := tag.unique codingPrime_isPrime codingPrime_phase_bound hq (layout ok).2
    (head_guard ok p.live.inside) (.refl _)
  exact ⟨match'.1 ▸ (layout ok).1, match'.2⟩

theorem Trace.nilRole {v : Vec2} {g q : Nat} {d : Int} (p : Trace [] v g) (hq : q<totalPhaseCount)
    (tag : InPhaseAt codingPrime q d v) : role q=.bound .high := by
  have eq := (tag.unique codingPrime_isPrime codingPrime_phase_bound hq (phase_ok .high).2
    (tagged _ _ _) p.live.action).1
  exact eq ▸ (phase_ok .high).1

end Planar.Small
