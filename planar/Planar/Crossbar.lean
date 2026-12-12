import Planar.Cargo

/-!
# Groups made of two transfers

A left stroke consumes one unit on the left and puts three on the right.
A right stroke consumes one on the right and puts five on the left.
The word L (R L⁵)^j L^(14q−1) consumes 14q units on the left and makes
14(3q+j) on the right. Its first stroke funds the detours R L⁵.
-/

namespace Planar.Shuttle

/-- The side to take one unit from. -/
inductive Side
  | left | right
  deriving DecidableEq

/-- One directed transfer of units. -/
def Side.Move : Side → Nat → Nat → Nat → Nat → Prop
  | .left,a,b,c,d => a=c+1 ∧ d=b+3
  | .right,a,b,c,d => c=a+5 ∧ b=d+1

/-- A guard on the balances after a transfer. -/
inductive Check
  | free | left | right
  deriving DecidableEq

/-- A side change requires the indicated source to be empty. -/
def Check.Holds : Check → Nat → Nat → Prop
  | .free,_,_ => True
  | .left,a,_ => a=0
  | .right,_,b => b=0

namespace Task
variable (r : Task)

/-- Number of rightward detours in the word. -/
def extra := r.gain-3*r.quota

/-- Number of strokes in a group. -/
def width := 14*r.quota + 6*r.extra

/-- Right strokes among the first i letters. -/
def rights (i : Nat) := min ((i+4)/6) r.extra

/-- Stroke to execute after i letters. -/
def side (i : Nat) : Side :=
  if r.rights (i+1)=r.rights i then .left else .right

/-- Balances after i strokes from x and y. -/
def Paid (i x y a b : Nat) :=
  a+i=x+6*r.rights i ∧ b+4*r.rights i=y+3*i

theorem room : 1<r.width := by cases r <;> decide
theorem positive : 0<r.cycle := by cases r <;> decide
theorem quota_pos : 0<r.quota := by cases r <;> decide
theorem first : r.side 0=.left := by cases r <;> rfl
theorem ready (x y : Nat) : r.Paid 0 x y x y := by simp [Paid,rights]

variable {r} {i x y a b c d : Nat}

theorem Paid.step (book : r.Paid i x y a b) (move : (r.side i).Move a b c d) :
    r.Paid (i+1) x y c d := by
  unfold side at move
  unfold Paid rights at book ⊢
  split at move
  · rename_i eq
    change a=c+1 ∧ d=b+3 at move
    unfold rights at eq
    omega
  · rename_i ne
    change c=a+5 ∧ b=d+1 at move
    unfold rights at ne
    omega

theorem Paid.can (book : r.Paid i x y a b) (funds : 14*r.quota≤x) (time : i<r.width) :
    ∃ c d, (r.side i).Move a b c d := by
  have := r.quota_pos
  unfold Paid rights at book
  unfold width at time
  unfold side
  split
  · exact ⟨a-1,b+3,by change a=a-1+1 ∧ b+3=b+3; omega⟩
  · rename_i ne
    unfold rights at ne
    exact ⟨a+5,b-1,by change a+5=a+5 ∧ b=b-1+1; omega⟩

theorem Paid.close (book : r.Paid r.width x y a b) :
    a+14*r.quota=x ∧ b=y+14*r.gain := by
  have full : r.rights r.width=r.extra := by cases r <;> decide
  have bill : 3*r.quota+r.extra=r.gain := by cases r <;> decide
  unfold Paid at book
  rw [full,width] at book
  omega

end Task

/-- A control node. In a group we remember the destination, branch,
number of earlier groups modulo the test modulus, and current position. -/
inductive Node
  | enter (s : Nat)
  | body (t : Nat) (r : Task) (m i : Nat)
  | turn (t : Nat)
  deriving DecidableEq

/-- The instruction at a node, independent of its successor. -/
def Node.side : Node → Side
  | .enter _ => .left
  | .body _ r _ i => r.side i
  | .turn _ => .right

/-- Finite control graph. A turn ends the outward pass; a return ends
the homeward pass. Entry executes the initial L of the first group. -/
inductive Arc : Node → Node → Check → Prop
  | start {s t r} (small : t≤278) (rule : Order s r t) :
      Arc (.enter s) (.body t r 0 1) .free
  | work {t r m i} (more : i+1<r.width) :
      Arc (.body t r m i) (.body t r m (i+1)) .free
  | repeatGroup {t r m i} (last : i+1=r.width) :
      Arc (.body t r m i) (.body t r ((m+1)%r.cycle) 0) .free
  | turn {t r m i} (last : i+1=r.width) (allow : r.accepts (m+1)) :
      Arc (.body t r m i) (.turn t) .left
  | pump {t} : Arc (.turn t) (.turn t) .free
  | home {t} : Arc (.turn t) (.enter t) .right

/-- A node with its two balances. -/
structure Scene where
  /-- Transfer to perform next. -/
  node : Node
  /-- Units on the left. -/
  a : Nat
  /-- Units on the right. -/
  b : Nat

/-- Guarded motion between two scenes. -/
def Edge (x y : Scene) :=
  ∃ g, Arc x.node y.node g ∧ x.node.side.Move x.a x.b y.a y.b ∧ g.Holds y.a y.b

/-- Start a pass at machine label s with load x. -/
def entry (s x : Nat) : Scene := ⟨.enter s,14*x,0⟩

end Planar.Shuttle
