import Planar.Filter

/-! Two address fields in one unary length implement the finite program. -/

namespace Planar.Store
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open Mortality Mortality.OneCounter Mortality.Compiler Mortality.Compiler.FixedForward
open Planar.Network

/-- Number of columns in one address row. -/
abbrev H : Nat := 133533009
/-- Final dispatch row. -/
abbrev last : Nat := 400
/-- Width of the complete address field. -/
abbrev C : Nat := H*(last+1)
/-- Fixed bias providing headroom for arithmetic calls. -/
abbrev base : Nat := 2*C
/-- Modulus recovering the address and the data modulo thirty. -/
def period := 30*C

/-- Operations available after an edge has been selected. -/
inductive O | half | third | two | three | hold | advance deriving DecidableEq,Repr

/-- Common modulus distinguishing the final row and all operation colors. -/
abbrev Q : Nat := 3609

/-- Low residue distinguishing an operation from the source-state class. -/
def O.color : O → Nat | .half => 0 | .third => 2 | .two => 3 | .three => 4 | .hold => 5 | .advance => 6

/-- Required physical residue at the dispatch row. -/
def O.residue (o : O) := Q-1-(9*last+o.color)

/-- Physical operation implementing a supported instruction. -/
def op : Instruction → O
  | .divideTwoOdd => .half | .divideThreeTwo => .third
  | .contractTwo => .two | .contractThree => .three
  | .congruenceTest _ _ => .hold | .increment => .advance

/-- Beginning of the operation’s disjoint interval of keys. -/
def O.keyBase : O → Nat
  | .half => 18766800 | .third => 37533602 | .two => 56300403 | .three => 75067204 | .hold => 93834005 | .advance => 112600806

/-- Scale on a target state before the arithmetic operation. -/
def O.factor : O → Nat | .half => 43308 | .third => 64962 | .two => 54135 | .three => 36090 | _ => 21654

/-- Column encoding the operation and its target state. -/
def O.key (o : O) (t : Nat) := o.keyBase+o.factor*t

/-- Fixed subtraction preparing a call to the common arithmetic routine. -/
def O.fee (o : O) : Nat :=
  (match o with
  | .half => base | .third => 2*base | .two => 3*(base/2) | .three => 2*(base/3)
  | .hold => 2*C+1 | .advance => C+1) - (last*H + o.keyBase)

/-- Action of the routine before its final return letter. -/
def O.exec : O → Nat → Nat → Prop
  | .half => Address.run .half | .third => Address.run .third
  | .two => Address.run .two | .three => Address.run .three
  | .hold | .advance => fun n y => y=n+2*C+1

/-- Column encoding a logical state before edge selection. -/
def lowState (s : Nat) := 21654*s+1

/-- Physical length encoding a logical counter, row, and column. -/
def pack (x row col : Nat) := C*(x+1)-(base+row*H+col+1)

/-- Exact arithmetic invariant without truncated subtraction. -/
def Represents (n x row col : Nat) : Prop := n+1+base+row*H+col=C*(x+1)

theorem represents_pack {x i l : Nat} (hx : 3≤x) (hi : i≤last) (hl : l<H) :
    Represents (pack x i l) x i l := by unfold Represents pack; norm_num [base,C,last,H] at *; omega

theorem unique_pack {n x i l : Nat} (h : Represents n x i l) : n=pack x i l := by
  unfold Represents at h; unfold pack; omega

/-- Address field recovered from a physical residue. -/
def tag (r : Nat) := C-1-r%C
/-- Index of the candidate program edge. -/
def row (r : Nat) := tag r/H
/-- Low address field that changes from source to target. -/
def col (r : Nat) := tag r%H
/-- Successor of the logical counter modulo thirty. -/
def datum (r : Nat) := ((r+1+base+tag r)/C)%30

theorem recover {n x i l : Nat} (h : Represents n x i l) (hi : i≤last) (hl : l<H) :
    row (n%period)=i ∧ col (n%period)=l ∧ datum (n%period)=(x+1)%30 := by
  unfold Represents at h
  unfold row col datum tag period
  norm_num [base,C,last,H] at *; omega

theorem no_delimiter {n x i l : Nat} (h : Represents n x i l) (hi : i≤last) (hl : l<H) (pos : 0<l) :
    n%period ≠ period-1 := by
  have eq := (recover h hi hl).2.1
  intro bad
  rw [bad] at eq
  exact Nat.ne_of_gt pos (eq.symm.trans (by decide : col (period-1)=0))

/-- Elementary transitions of the packed program. -/
inductive R | high | choose | low | seal | call (o : O) deriving DecidableEq,Repr

/-- All six routine calls. -/
def ops := [O.half,.third,.two,.three,.hold,.advance]
/-- All filter transitions of the packed program. -/
def rules := [R.high,.choose,.low,.seal] ++ ops.map R.call

/-- Instruction enabledness on the logical residue. -/
def domain (k : Instruction) (m : Nat) : Bool := match k with
  | .divideTwoOdd => m%2==0 | .divideThreeTwo => m%3==0 | .contractTwo | .contractThree => m%5==0
  | .congruenceTest 2 _ => m%2!=0 | .congruenceTest 3 _ => m%3!=0
  | .increment => true | .congruenceTest _ _ => false

/-- Periodic condition required by a transition. -/
def R.test (r : R) (v : Nat) : Bool := match r with
  | .high => row v < last
  | .low => col v < H-1
  | .choose => (fixedProgram.edges[row v]?).any fun e =>
      col v==lowState e.source && domain e.instruction (datum v)
  | .seal => (fixedProgram.edges[row v]?).any fun e => col v == (op e.instruction).key e.target
  | .call o => v%Q==o.residue

/-- Distinct delimiter offsets for the transition tables. -/
def R.color : R → Nat
  | .high => 1 | .choose => 2 | .low => 3 | .seal => 4
  | .call .half => 5 | .call .third => 6 | .call .two => 7 | .call .three => 8
  | .call .hold => 9 | .call .advance => 10

/-- Residue table with the final slot reserved. -/
def R.mask (r : R) : ROM.Mask := ⟨period,by decide,(fun v => v+1!=period && r.test v),r.color⟩

/-- Number of zeros charged to the transition. -/
def R.fee : R → Nat | .high => H | .low => 1 | .call o => o.fee | _ => 0

/-- Row selection or column rewriting. -/
inductive Mode | high | low deriving DecidableEq

/-- Mode in which a transition may start. -/
def R.src : R → Mode | .low | .seal => .low | _ => .high
/-- Mode after the transition completes. -/
def R.dst : R → Mode | .choose | .low => .low | _ => .high

/-- Relation on the length after the fixed subtraction. -/
def R.exec : R → Nat → Nat → Prop | .call o => fun x y => o.exec x (y+1) | _ => fun x y => x=y

/-- One authenticated packed-program transition. -/
def Step (s t : Mode × Nat) : Prop :=
  ∃ r : R, s.1=r.src ∧ t.1=r.dst ∧ r.mask.allowed (s.2%period)=true ∧
    r.fee≤s.2 ∧ r.exec (s.2-r.fee) t.2

theorem allowed_iff (r : R) {n x i l : Nat} (h : Represents n x i l) (hi : i≤last) (hl : l<H) (pos : 0<l) :
    r.mask.allowed (n%period)=true ↔ r.test (n%period)=true := by
  have nd := no_delimiter h hi hl pos
  simp [R.mask,show n%period+1≠period by omega]

theorem edge_index_bound {i : Nat} {e : Edge Nat} (h : fixedProgram.edges[i]?=some e) :
    i ≤ last := by
  have eq := List.getElem?_eq_some_iff.mp h
  have len : fixedProgram.edges.length=378 := by decide
  obtain ⟨hi,_⟩ := eq; unfold last; omega

theorem tag_bounds (s : Nat) (h : s≤278) : 0<lowState s ∧ lowState s<18766800 := by unfold lowState; omega

theorem key_bounds (o : O) (t : Nat) (h : t≤278) :
    18766800 ≤ o.key t ∧ o.keyBase≤o.key t ∧ o.key t<o.keyBase+18766800 ∧ o.key t<H := by
  cases o <;> simp [O.key,O.factor,O.keyBase,H] <;> omega

theorem key_color (o : O) (t : Nat) : o.key t % Q = o.color := by
  cases o <;> simp [O.key,O.keyBase,O.factor,O.color,Q] <;> omega

theorem call_residue {n x i l : Nat} (h : Represents n x i l) (o : O) :
    ((n%period)%Q=o.residue) ↔ (9*i+l)%Q=9*last+o.color := by
  unfold Represents at h
  cases o <;> simp [period,Q,O.residue,O.color,base,C,H,last] at h ⊢ <;> omega

theorem input_cannot_call {i s : Nat} (o : O)
    (h : (9*i+lowState s)%Q=9*last+o.color) : False := by
  cases o <;> norm_num [Q,last,O.color,lowState] at h <;> omega

theorem dispatch_unique {i t : Nat} {a o : O} (hi : i≤last)
    (h : (9*i+a.key t)%Q=9*last+o.color) : i=last ∧ a=o := by
  rw [Nat.add_mod, key_color] at h
  cases a <;> cases o <;> norm_num [Q,last,O.color] at h hi ⊢ <;> omega

theorem dispatch_key (o : O) (t : Nat) : (9*last+o.key t)%Q=9*last+o.color := by
  rw [Nat.add_mod, key_color]; cases o <;> decide

theorem domain_iff {e : Edge Nat} {x : Nat} (hs : SupportedInstruction e.instruction) :
    domain e.instruction ((x+1)%30)=true ↔ ∃ y, e.instruction.evaluate x=some y := by
  generalize he : e.instruction=ins at hs ⊢
  cases hs <;> simp [domain,Instruction.evaluate] <;> omega

theorem call_correct {e : Edge Nat} {x y n : Nat} (ht : e.target≤278) (supp : SupportedInstruction e.instruction)
    (ev : e.instruction.evaluate x=some y) (h : Represents n x last ((op e.instruction).key e.target)) :
    (∀ out, (op e.instruction).fee≤n → (op e.instruction).exec (n-(op e.instruction).fee) (out+1) →
        Represents out y 0 (lowState e.target)) ∧
    (4≤x → 4≤y → (op e.instruction).fee≤n ∧ 4≤n-(op e.instruction).fee ∧
      (op e.instruction).exec (n-(op e.instruction).fee) (pack y 0 (lowState e.target)+1)) := by
  generalize he : e.instruction=ins at supp ev ⊢ h
  constructor
  · intro out enough oe
    cases supp <;> simp [Represents,lowState,op,O.key,O.keyBase,O.factor,O.fee,O.exec,Address.run,
      Instruction.Relates,Instruction.evaluate,base,C,last,H] at h ev oe enough ⊢ <;> omega
  · intro hx hy
    cases supp with
    | divideTwo =>
      obtain rfl := Instruction.evaluate_divideTwoOdd_iff.mp ev
      simp [Represents,pack,lowState,op,O.key,O.keyBase,O.factor,O.fee,O.exec,Address.run,
        Instruction.Relates,Instruction.evaluate,base,C,last,H] at h ⊢; omega
    | divideThree =>
      obtain rfl := Instruction.evaluate_divideThreeTwo_iff.mp ev
      simp [Represents,pack,lowState,op,O.key,O.keyBase,O.factor,O.fee,O.exec,Address.run,
        Instruction.Relates,Instruction.evaluate,base,C,last,H] at h ⊢; omega
    | contractTwo | contractThree | testTwo | testThree | increment =>
      simp [Represents,pack,lowState,op,O.key,O.keyBase,O.factor,O.fee,O.exec,Address.run,
      Instruction.Relates,Instruction.evaluate,base,C,last,H] at h ev ⊢ ; omega

end Planar.Store
