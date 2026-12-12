import Planar.Settlement

/-!
# Compiling a move

First choose the counter by climbing the axis and traversing the
calibration path. In the comb, climb to the appropriate row, turn
right, then step up onto a tooth or finish on the answer column.
-/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve

/-- An actual path, measured in fourteen-digit units. -/
def Reached (g : Gauge) (n : Nat) :=
  Reaches g.program.Step (14*g.bias) (14*n)

/-- A low arrival in the input column of s. -/
def Arrived (g : Gauge) (x s : Nat) :=
  ∃ l, 0<l ∧ l<launch ∧ g.Reached (g.pack x l (input s))

variable {g : Gauge} {x w c l s j d n m : Nat}

private theorem rise (run : g.Reached n) (a : g.Code n w c) (b : g.Code m (w+1) c)
    (good : g.Legal m) : g.Reached m := by
  have eq : 14*m=14*n+14*g.width := by
    unfold Code at a b
    rw [Nat.mul_succ] at b
    omega
  exact run.tail ⟨eq.symm ▸ (.grow : Move g.program.board (14*n) (14*n+14*g.width)),
    m,rfl,good⟩

private theorem right (run : g.Reached n) (a : g.Code n w c) (b : g.Code m w (c+1))
    (good : g.Legal m) (bound : c+1≤ramp+goal) : g.Reached m := by
  have large := b.size bound
  have eq : 14*n=14*m+14 := by unfold Code at a b; omega
  exact run.tail ⟨.slide (by omega) eq,m,rfl,good⟩

private theorem axis (g : Gauge) (w : Nat) : g.Reached (g.address w 0) := by
  have code (v : Nat) := g.enter v (c := 0) (by decide)
  induction w with
  | zero =>
    rw [show g.address 0 0=g.bias by simp [address]]
    exact .refl _
  | succ w ih => exact rise ih (code w) (code _) ⟨_,_,.axis _,(code _).marks⟩

theorem choose (g : Gauge) (x : Nat) : g.Arrived x 278 := by
  have through (c : Nat) (h : c≤ramp) : g.Reached (g.address (g.level x 0) c) := by
    induction c with
    | zero => exact g.axis _
    | succ c ih =>
      have a := g.enter (g.level x 0) (c := c) (by omega)
      have b := g.enter (g.level x 0) (c := c+1) (by omega)
      exact right (ih (by omega)) a b ⟨_,_,.path x _ (by omega) h,b.marks⟩ (by omega)
  have start := g.enter (g.level x 0) (c := ramp) (by omega)
  have endAt := g.encode x 1 (c := input 278) (by decide)
  exact ⟨1,by decide,by decide,rise (through _ le_rfl) start endAt
    (exact_site (.inputLine le_rfl (by decide) (by simp)) endAt)⟩

private theorem climb (le : l≤j) (along : ∀ i, l ≤ i → i≤j → g.site x s i c)
    (run : g.Reached (g.pack x l c)) : g.Reached (g.pack x j c) := by
  induction j, le using Nat.le_induction with
  | base => exact run
  | succ j h ih =>
    have p := along _ (show l≤j+1 by omega) le_rfl
    have b := g.encode x (j+1) (bounds p).2
    exact rise (ih fun i lo hi => along i lo (by omega)) (g.encode x j (bounds p).2) b
      (exact_site p b)

private theorem traverse (le : c≤d) (along : ∀ i, c ≤ i → i≤d → g.site x s l i)
    (run : g.Reached (g.pack x l c)) : g.Reached (g.pack x l d) := by
  induction d, le using Nat.le_induction with
  | base => exact run
  | succ d h ih =>
    have p := along _ (show c≤d+1 by omega) le_rfl
    have hi := (bounds p).2
    have b := g.encode x l hi
    exact right (ih fun i lo hi => along i lo (by omega))
      (g.encode x l (c := d) (by omega)) b (exact_site p b) (by omega)

private theorem reachBar (small : s≤278) (state : g.Arrived x s) :
    g.Reached (g.pack x (row s (g.clock x)) (input s)) := by
  obtain ⟨l,pos,low,run⟩ := state
  have clock := g.clock_lt x
  unfold launch at low
  exact climb (by unfold row; omega) (s := s) (fun i lo hi =>
    .inputLine small (by unfold row at hi ⊢; omega) (by omega)) run

theorem route (small : s≤278) (state : g.Arrived x s) (req : Request x s d) :
    g.Reached (g.pack x (row s (g.clock x)+1) d) := by
  have src := input_bound s
  have dst := req.bound
  have le : input s≤d := by omega
  have hi : d≤goal := by unfold goal; omega
  have bar (i : Nat) (lo : input s ≤ i) (bound : i≤d) : g.site x s (row s (g.clock x)) i :=
    .bar small (g.clock_lt x) lo (by unfold goal; omega) (fun e => False.elim (by unfold goal at e; omega))
  have b := g.encode x (row s (g.clock x)+1) hi
  exact rise (traverse le bar (reachBar small state)) (g.encode x _ hi) b
    (exact_site (.tooth small req) b)

theorem report (small : s≤278) (state : g.Arrived x s) (test : Tests x s 1) :
    g.Reached (g.pack x last goal) := by
  let l := row s (g.clock x)
  have pos : 0<l := by unfold l row; omega
  have top : l≤last := by have := g.clock_lt x; unfold l row last; omega
  have bar (i : Nat) (lo : input s ≤ i) (hi : i≤goal-1) : g.site x s l i :=
    .bar small (g.clock_lt x) lo (by unfold goal at hi ⊢; omega) (fun _ => ⟨rfl,test⟩)
  have endAt := traverse (by have := input_bound s; unfold goal; omega) bar (reachBar small state)
  have b := g.encode x l (le_refl goal)
  have done := right endAt (g.encode x l (c := goal-1) (by decide)) b
    (exact_site (.answer pos top) b) (by decide)
  exact climb top (s := 1) (fun _ lo hi => .answer (pos.trans_le lo) hi) done

/-- A tooth at offset 360k lands at offset r · 360k. -/
def landing (r : Ratio) (s z : Nat) := (360/r.den)*r.num*(30*s+30+z)

theorem call {r : Ratio} {t y : Nat} (small : s≤278) (bound : t≤278)
    (state : g.Arrived x s) (req : Request x s (key r t)) (act : Effect r x y) :
    g.Arrived y t := by
  let j := landing r s (g.clock x)
  have clock := g.clock_lt x
  have low : 0<j ∧ j<launch := by
    cases r <;> norm_num [j,landing,Ratio.den,Ratio.num,launch] <;> omega
  have seat : r.num*(row s (g.clock x)+1)=r.den*j+r.num*launch := by
    cases r <;> norm_num [j,landing,row,Ratio.den,Ratio.num,launch] <;> ring
  have p : g.site x s (row s (g.clock x)+1) (key r t) := .tooth small req
  have q : g.site y t j (input t) :=
    .inputLine bound (by unfold launch at low; unfold row; omega) (by omega)
  have a := g.encode x (row s (g.clock x)+1) (bounds p).2
  have b := g.encode y j (bounds q).2
  have size := a.size (Nat.add_le_add_left (bounds p).2 _)
  have positive := b.size (Nat.add_le_add_left (bounds q).2 _)
  exact ⟨j,low.1,low.2,(route small state req).tail
    (call_step (exact_site q b) size (by omega) (discharge a b act seat))⟩

end Planar.Street.Gauge
