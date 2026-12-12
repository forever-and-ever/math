import Planar.CopyDial

/-! # Executing a stroke through the two dials -/

namespace Planar.Shuttle
open Mortality
open Mortality.OneCounter (Reaches)

/-- Clock state and balances, measured in individual ticks. -/
structure Point where
  /-- Time and two label dials. -/
  board : Board
  /-- Units on the left. -/
  a : Nat
  /-- Units on the right. -/
  b : Nat

/-- An authorized pen movement and corresponding transfer. -/
def Tick (x y : Point) :=
  ∃ s p g, x.board.Permit s p ∧ y.board=x.board.tick p ∧ s.Move x.a x.b y.a y.b ∧
    y.board.Site g ∧ g.Holds y.a y.b

/-- Position between nodes. -/
def line (i j x y : Nat) : Point := ⟨⟨0,i,j⟩,period*x,period*y⟩

/-- Starting position for input n. -/
def root (n : Nat) : Point := line 0 (Node.enter 1).code (14*2^n) 0

variable {s : Side} {x y i j a b t n : Nat} {q : Node} {g : Check}

private theorem allot (move : s.Move x y a b) :
    s.Ledger period (period*x) (period*y) (period*a) (period*b) := by
  cases s <;> simp only [Side.Move,Side.Ledger,period] at move ⊢ <;> omega

private theorem pay (move : s.Move x y a b) (active : t<period)
    (book : s.Ledger t (period*x) (period*y) i j) :
    ∃ u v, s.Move i j u v := by
  cases s with
  | left =>
    refine ⟨i-1,j+3,?_⟩
    change i=i-1+1 ∧ j+3=j+3
    simp only [Side.Move,Side.Ledger,period] at move book active
    omega
  | right =>
    refine ⟨i+5,j-1,?_⟩
    change i+5=i+5 ∧ j=j-1+1
    simp only [Side.Move,Side.Ledger,period] at move book active
    omega

private theorem write (fit : q.Fits) (prev : i<blue) (dest : j<red)
    (joint : Pair q.code j g) (move : q.side.Move x y a b) (check : g.Holds a b) :
    Reaches Tick (line i q.code x y) (line q.code j a b) := by
  have small := (Node.size fit).2
  have part (t : Nat) (le : t≤period) :
      ∃ l r, Reaches Tick (line i q.code x y) ⟨Board.route i q.code j t,l,r⟩ ∧
        q.side.Ledger t (period*x) (period*y) l r := by
    induction t with
    | zero =>
      rw [Board.depart prev small]
      exact ⟨_,_,.refl _,q.side.initial _ _⟩
    | succ t ih =>
      obtain ⟨l,r,path,book⟩ := ih (by omega)
      obtain ⟨p,permit,advance⟩ := Board.issue (k := j) prev fit le
      obtain ⟨u,v,transfer⟩ := pay move le book
      have next := book.next transfer
      refine ⟨u,v,path.tail ?_,next⟩
      rcases le.eq_or_lt with eq|lt
      · rw [eq] at next
        obtain ⟨rfl,rfl⟩ := next.unique (allot move)
        refine ⟨_,_,g,permit,advance,transfer,?_,Check.scale.mpr check⟩
        change (Board.route i q.code j (t+1)).Site g
        rw [eq,Board.arrive prev small dest]
        exact ⟨⟨(by decide : 0<period),small,dest⟩,fun _ => joint,fun h => (h rfl).elim,fun h => by contradiction⟩
      · exact ⟨_,_,.free,permit,advance,transfer,Board.middle prev small (by omega) lt,trivial⟩
  obtain ⟨l,r,path,book⟩ := part period le_rfl
  obtain ⟨rfl,rfl⟩ := book.unique (allot move)
  rw [Board.arrive prev small dest] at path
  exact path

private theorem follow {z : Scene} (path : Reaches Edge (entry 1 (2^n)) z) :
    z.node.Fits ∧ ∃ i<blue, Reaches Tick (root n) (line i z.node.code z.a z.b) := by
  induction path with
  | refl => exact ⟨by change 1≤278; decide,0,by decide,.refl _⟩
  | @tail p q _ step ih =>
    obtain ⟨fit,i,low,path⟩ := ih
    obtain ⟨_,arc,move,check⟩ := step
    have next := Node.next fit arc
    have reach := write fit low ((Node.size next).2.trans (by decide : blue<red))
      (.step fit arc) move check
    exact ⟨next,_,(Node.size fit).2,path.trans reach⟩

theorem drive (halt : SourceMachine.U2Halts n) :
    ∃ a b, Reaches Tick (root n) ⟨.last,a,b⟩ := by
  obtain ⟨x,pos,reach⟩ := encode halt
  obtain ⟨fit,i,low,path⟩ := follow reach
  have funds : (Node.enter 278).side.Move (14*x) 0 (14*x-1) 3 :=
    ⟨by omega,rfl⟩
  have final := write (q := .enter 278) fit low (by decide : 0<red) .finish funds trivial
  exact ⟨_,_,path.trans final⟩

end Planar.Shuttle
