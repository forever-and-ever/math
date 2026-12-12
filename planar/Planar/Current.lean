import Planar.Dials

/-!
# A stroke spread over one period

On every tick the same side loses one unit. The source is copied
before the destination can change. Reaching the final dials therefore
certifies the halt node even before checking the last transfer.
-/

namespace Planar.Shuttle
open Mortality

/-- Totals after i ticks of a stroke. -/
def Side.Ledger : Side → Nat → Nat → Nat → Nat → Nat → Prop
  | .left,i,x,y,a,b => a+i=x ∧ b=y+3*i
  | .right,i,x,y,a,b => a=x+5*i ∧ b+i=y

variable {n : Nat} {b c : Board} {s : Side} {p : Pen} {g : Check}
  {x y i j a d : Nat}

theorem Side.initial (s : Side) (x y : Nat) : s.Ledger 0 x y x y := by
  cases s <;> simp [Ledger]

theorem Side.Ledger.next (h : s.Ledger i x y a d) (go : s.Move a d n j) :
    s.Ledger (i+1) x y n j := by
  cases s <;> simp only [Side.Ledger,Side.Move] at h go ⊢ <;> omega

theorem Side.Ledger.whole (h : s.Ledger period (period*x) (period*y) a d) :
    ∃ u v, a=period*u ∧ d=period*v ∧ s.Move x y u v := by
  cases s with
  | left =>
    refine ⟨x-1,y+3,?_⟩
    simp only [Side.Ledger,Side.Move,period,Nat.mul_add,Nat.mul_sub] at h ⊢
    simp only [and_true]
    omega
  | right =>
    refine ⟨x+5,y-1,?_⟩
    simp only [Side.Ledger,Side.Move,period,Nat.mul_add,Nat.mul_sub] at h ⊢
    simp only [true_and]
    omega

theorem Side.Ledger.unique {a' d'} (h : s.Ledger i x y a d)
    (k : s.Ledger i x y a' d') : a=a' ∧ d=d' := by
  cases s <;> simp only [Side.Ledger] at h k <;> omega

theorem Check.scale :
    g.Holds (period*a) (period*d) ↔ g.Holds a d := by
  cases g <;> simp [Holds,period]

theorem Board.carry (small : b.Small) (yes : b.Permit s p) (step : c=b.tick p)
    (ok : c.Site g) :
    (c.t=b.t+1 ∧ c.reading=b.reading) ∨ (b.t+1=period ∧ c.t=0 ∧ c.i=b.reading) := by
  obtain ⟨t,l,r⟩ := small
  obtain ⟨_,early,late⟩ := yes
  have joint := ok.copy
  subst c
  have holds : b.t<handoff → (b.tick p).j=b.j := by
    intro lt
    simp [tick,early lt,Nat.mod_eq_of_lt r]
  have keeps : handoff≤b.t → (b.tick p).i=b.i := by
    intro le
    simp [tick,late le,Nat.mod_eq_of_lt l]
  have time : (b.tick p).t=(b.t+1)%period := rfl
  unfold Board.reading
  simp only [handoff,period] at holds keeps joint time t ⊢
  split_ifs <;> omega

/-- Certificate for a partially executed node. -/
def Current (n : Nat) (b : Board) (a d : Nat) :=
  b.Small ∧ ∃ (q : Node) (x y : Nat), q.Fits ∧ b.reading=q.code ∧ Sound n q x y ∧
    q.side.Ledger b.t (period*x) (period*y) a d

theorem Current.initial (n : Nat) :
    Current n .first (period*(14*2^n)) 0 :=
  ⟨Board.firstSite.bounded,.enter 1,14*2^n,0,by change 1≤278; decide,rfl,
    .start (.start n),Side.initial .left (period*(14*2^n)) 0⟩

theorem Current.finish (good : Current n b a d) (yes : b.Permit s p)
    (stop : Board.last=b.tick p) : SourceMachine.U2Halts n := by
  obtain ⟨small,q,x,y,fit,code,run,_⟩ := good
  rcases Board.carry small yes stop Board.lastSite with h|⟨_,_,eq⟩
  · have zero : Board.last.t=0 := rfl
    omega
  · obtain rfl : Node.enter 278=q :=
      Node.unique (by change 278≤278; rfl) fit (eq.trans code)
    cases run with
    | start h => exact h.halt

private theorem resume {q : Node} (fit : q.Fits) (run : Sound n q x y)
    (small : c.Small) (zero : c.t=0) (eq : c.i=q.code) (edge : Pair c.i c.j g)
    (move : q.side.Move x y a d) (ok : g.Holds a d) :
    Current n c (period*a) (period*d) ∨ SourceMachine.U2Halts n := by
  generalize h : c.i=u at eq edge
  generalize k : c.j=v at edge
  cases edge with
  | start => have := (Node.size fit).1; omega
  | @step l r g left arc =>
    obtain rfl := Node.unique left fit eq
    have read : c.reading=r.code := by simp [Board.reading,zero,k,handoff]
    exact .inl ⟨small,r,a,d,Node.next left arc,read,run.advance arc move ok,
      zero.symm ▸ r.side.initial _ _⟩
  | finish =>
    obtain rfl : Node.enter 278=q := Node.unique (by change 278≤278; rfl) fit eq
    cases run with
    | start h => exact .inr h.halt

theorem Current.next (good : Current n b x y) (yes : b.Permit s p) (step : c=b.tick p)
    (move : s.Move x y a d) (site : c.Site g) (ok : g.Holds a d) :
    Current n c a d ∨ SourceMachine.U2Halts n := by
  obtain ⟨small,q,i,j,fit,code,run,book⟩ := good
  obtain ⟨r,right,mark,rfl⟩ := yes.1
  obtain rfl := Node.unique right fit (mark.symm.trans code)
  have next := book.next move
  rcases Board.carry small yes step site with ⟨h,e⟩|⟨h,z,e⟩
  · exact .inl ⟨site.bounded,_,i,j,fit,e.trans code,run,h.symm ▸ next⟩
  · rw [h] at next
    obtain ⟨u,v,rfl,rfl,last⟩ := next.whole
    exact resume fit run site.bounded z (e.trans code) (site.edge z) last (Check.scale.mp ok)

end Planar.Shuttle
