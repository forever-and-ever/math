import Planar.Splice

/-! Canonical computations factor into fused generators without changing their action. -/

namespace Planar.Splice
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation FixedForward Tape Small Store
open Planar.Network (A ariths play point_nz)
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

/-- Projective action of a word in the unfused interpreter. -/
def Acts (w : List Small.Atom) (s t : Vec2) := SameLine (play (Small.expand w) s) t
/-- Projective path represented by whole fused generators. -/
def Path (s t : Vec2) := ∃ w, Spells w ∧ Acts w s t

theorem Acts.thenDo {u v : List Small.Atom} {s t r : Vec2} (p : Acts u s t) (q : Acts v t r) :
    Acts (u++v) s r := by
  simpa [Acts,Small.expand] using physicalWordAction_append_sameLine codingPrime (Small.expand u) (Small.expand v) p q

theorem singleAct {x : Small.Atom} {s t : Vec2} (h : SameLine (play x.word s) t) : Acts [x] s t := by
  simpa [Acts,Small.expand] using h

theorem Path.chain {s t u : Vec2} (p : Path s t) (q : Path t u) : Path s u := by
  obtain ⟨a,wa,pa⟩ := p
  obtain ⟨b,wb,pb⟩ := q
  exact ⟨a++b,wa.append wb,pa.thenDo pb⟩

private theorem fullTurns (k t n : Nat) :
    Acts (List.replicate k .turn) (point dispatch (k*Q+t) n) (point dispatch t n) := by
  induction k with
  | zero => simpa using (show Acts [] (point dispatch t n) (point dispatch t n) from SameLine.refl _)
  | succ k ih =>
    have le : Q≤(k+1)*Q+t := by rw [Nat.succ_mul];omega
    have step := (Network.zeros dispatch _ n Q (by decide)).1 le
    rw [show (k+1)*Q+t-Q=k*Q+t by rw [Nat.succ_mul];omega] at step
    exact (singleAct (x := .turn) step).thenDo ih

private theorem dispatchWord (o : Store.O) {n : Nat} (hn : 0<n)
    (ok : (R.call o).mask.allowed (n%period)=true) (fee : o.fee≤n) :
    ∃ pre, Spells pre ∧ Acts (pre++[.exitOp o]) (point (phase .high) n n)
      (point (Small.O.input o) (n-o.fee) (n-o.fee)) := by
  cases n with
  | zero => omega
  | succ n =>
    have rem := (residue_guard o _).1 ok
    have t := tail_spec o
    have eq : n=(n/Q)*Q+tailZeros o := by unfold Q at rem t ⊢; omega
    have scan := fullTurns (n/Q) (tailZeros o) (n+1)
    rw [←eq] at scan
    have start := singleAct (x := .select) (zero (phase .high) dispatch n (n+1))
    let j := Small.O.input o
    have zz := (Network.zeros dispatch (tailZeros o) (n+1) (tailZeros o) (by decide)).1 (Nat.le_refl _)
    rw [Nat.sub_self] at zz
    have mid := physicalWordAction_append_sameLine codingPrime _ [letter dispatch j 1 0 0] zz (marker _ _ _)
    have exit := singleAct (x := .exitOp o) (physicalWordAction_append_sameLine codingPrime _ _ mid
      ((Network.shifts j (n+1) _ (exit_bound o)).1 fee))
    exact ⟨_,(token (x := .select) ⟨trivial,rfl⟩).append (repeats (token (x := .turn) ⟨trivial,rfl⟩) (n/Q)),
      (start.thenDo scan).thenDo exit⟩

private theorem arithmetic (a : A) {x y : Nat} (hx : 4≤x) (hy : 4≤y) (ev : Address.run a.op x y) :
    ∃ w : Block, WordOver a.locals w ∧ travel w a.input=some a.output ∧
      Acts (w.map (.op a)) (point a.input x x) (point a.output y y) := by
  have eval : a.edge.instruction.evaluate x=some y := by cases a <;> exact ev
  refine ⟨_,retain_complete _ _ _ _ (Network.supported a) eval hx hy,canonical_path a x y,?_⟩
  rw [Acts,Small.expand_ops]
  exact (physicalWordAction_preserves_sameLine _ _ (canonical _ _)).trans
    ((edgeWord_correct _ _ _ _ (Network.supported a) eval).trans (canonical _ _).symm)

private theorem drain (k n : Nat) : Acts (List.replicate k .loop++[.finish])
    (point Network.growScan k n) (point A.two.output n n) := by
  induction k with
  | zero => exact singleAct (x := .finish) (marker _ _ _)
  | succ k ih => exact (singleAct (x := .loop) (zero _ _ _ _)).thenDo ih

theorem callStep (o : Store.O) {n y : Nat} (hn : 0<n) (ok : (R.call o).mask.allowed (n%period)=true)
    (enough : o.fee≤n) (hx : 4≤n-o.fee) (hy : 4≤y+1) (ev : o.exec (n-o.fee) (y+1)) :
    Path (point (phase .high) n n) (point (phase .high) y y) := by
  obtain ⟨pre,spell,act⟩ := dispatchWord o hn ok enough
  let x := n-o.fee
  have spliceA (a : A) (tag : core o=some a) (src : Small.O.input o=a.input)
      (compute : Address.run a.op x (y+1)) : Path (point (phase .high) n n) (point (phase .high) y y) := by
    obtain ⟨w,over,route,work⟩ := arithmetic a hx hy compute
    have back := singleAct (x := .back a) (shrink a.output (phase .high) y)
    rw [src] at act
    exact ⟨_,spell.append (routine o a tag over route),by simpa only [List.append_assoc] using
      ((act.thenDo work).thenDo back)⟩
  have additive (tag : core o=none) (entry : Small.O.input o=Network.growSource)
      (add : y+1=x+2*C+1) : Path (point (phase .high) n n) (point (phase .high) y y) := by
    obtain ⟨k,xe⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (show 0<x by omega))
    rw [entry] at act
    change Acts _ _ (point Network.growSource x x) at act
    rw [xe] at act
    have go := singleAct (x := .start) (Tape.grow Network.growSource Network.growScan k (2*C+1))
    have eq : k+1+(2*C+1)=y+1 := by omega
    have end' := (drain k (k+1+(2*C+1)))
    rw [eq] at go end'
    have back := singleAct (x := .back A.two) (shrink A.two.output (phase .high) y)
    refine ⟨_,spell.append ((token (x := .exitOp o) ⟨trivial,rfl⟩).append
      ((repeats (token (x := .loop) ⟨trivial,rfl⟩) k).append (token (x := .finish) ⟨trivial,rfl⟩))),?_⟩
    simpa only [parts,front,tag,List.append_assoc,List.cons_append,List.nil_append] using (((act.thenDo go).thenDo end').thenDo back)
  cases o with
  | half => exact spliceA .half rfl rfl ev
  | third => exact spliceA .third rfl rfl ev
  | two => exact spliceA .two rfl rfl ev
  | three => exact spliceA .three rfl rfl ev
  | hold | advance => exact additive rfl rfl ev

theorem route_step {s t : Mode × Nat} (step : Emission s t) : Path (atMode s) (atMode t) := by
  obtain ⟨r,hs,ht,allows,enough,ev,pos,margin⟩ := step
  cases s with | mk m x =>
    cases t with | mk m' y =>
      dsimp at hs ht;subst m;subst m'
      have slow (hr : r∈slowRules) : Path (point (phase r.src) x x) (point (dest r) (x-r.fee) (x-r.fee)) := by
        obtain ⟨w,over,act⟩ := emit_reader hr pos allows enough
        exact ⟨w,reader_spells over,act⟩
      cases r with
      | call o => exact callStep o pos allows enough (margin o rfl).1 (margin o rfl).2 ev
      | high | low | choose | «seal» => exact (show x-_=y from ev) ▸ slow (by decide)

theorem route_run {s t : Mode × Nat} (run : Reaches Emission s t) : Path (atMode s) (atMode t) := by
  induction run with
  | refl => exact ⟨[],.nil,SameLine.refl _⟩
  | tail _ edge ih => exact ih.chain (route_step edge)

end Planar.Splice
