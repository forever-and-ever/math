import Planar.Store

/-! Decode packed-program runs, including all intermediate address edits. -/

namespace Planar.Store
open Mortality Mortality.OneCounter Mortality.Compiler FixedForward Planar.Network
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

theorem index_mem {e : Edge Nat} {i : Nat} (atI : fixedProgram.edges[i]?=some e) : e ∈ fixedProgram.edges :=
  List.mem_of_getElem? atI

/-- Reachability by the original fixed one-counter program. -/
def MachineRun := Reaches (OneCounter.Step fixedProgram)

/-- Logical configuration and selected edge justified by a unfinished physical run. -/
inductive Ghost (start : Configuration Nat) : Mode × Nat → Prop
  | input {s : Configuration Nat} {i n : Nat} (path : MachineRun start s) (bound : s.state≤278)
      (rowBound : i≤last) (rep : Represents n s.counter i (lowState s.state)) : Ghost start (.high,n)
  | writing {s : Configuration Nat} {e : Edge Nat} {i l y n : Nat} (path : MachineRun start s)
      (idx : fixedProgram.edges[i]? = some e) (src : e.source=s.state)
      (ev : e.instruction.evaluate s.counter=some y) (pos : 0<l) (lt : l<H)
      (rep : Represents n s.counter i l) : Ghost start (.low,n)
  | output {s : Configuration Nat} {e : Edge Nat} {i y n : Nat} (path : MachineRun start s)
      (edge : e ∈ fixedProgram.edges) (src : e.source=s.state) (ev : e.instruction.evaluate s.counter=some y)
      (rowBound : i≤last) (rep : Represents n s.counter i ((op e.instruction).key e.target)) : Ghost start (.high,n)

private theorem enabled {r : R} {n x i l : Nat} (rep : Represents n x i l) (hi : i≤last) (hl : l<H)
    (pos : 0<l) (active : r.mask.allowed (n%period)=true) :
    (match r with
    | .high => decide (i<last)
    | .low => decide (l<H-1)
    | .choose => (fixedProgram.edges[i]?).any fun e => l==lowState e.source && domain e.instruction ((x+1)%30)
    | .seal => (fixedProgram.edges[i]?).any fun e => l==(op e.instruction).key e.target
    | .call o => decide ((9*i+l)%Q=9*last+o.color)) = true := by
  obtain ⟨ri,cl,da⟩ := recover rep hi hl
  have h := (allowed_iff r rep hi hl pos).1 active
  cases r with
  | call o => simpa [R.test,beq_iff_eq] using ((call_residue rep o).1 (by simpa [R.test] using h))
  | high | low | choose | «seal» => simpa [R.test,ri,cl,da,and_assoc] using h

private theorem high_step {n x i l : Nat} (h : Represents n x i l) (enough : H≤n) :
    Represents (n-H) x (i+1) l := by unfold Represents at h ⊢; rw [Nat.succ_mul]; omega

private theorem low_step {n x i l : Nat} (h : Represents n x i l) (enough : 1≤n) :
    Represents (n-1) x i (l+1) := by unfold Represents at h ⊢; omega

theorem ghost_step {start : Configuration Nat} {s t : Mode × Nat} (h : Ghost start s) (step : Step s t) :
    Ghost start t := by
  obtain ⟨r,rs,rt,active,enough,performed⟩ := step
  cases t with | mk mode out =>
    dsimp at rt; subst mode
    cases h with
    | @input s i n path bound ib rep =>
      have b := tag_bounds _ bound
      have en := enabled rep ib (by unfold H; omega) b.1 active
      cases r with
      | high =>
        have eq : n-H=out := performed
        exact eq ▸ Ghost.input path bound (Nat.succ_le_of_lt (of_decide_eq_true en)) (high_step rep enough)
      | choose =>
        simp only at en
        cases idx : fixedProgram.edges[i]? with
        | none => simp [idx] at en
        | some e =>
          simp [idx] at en
          have src : e.source=s.state := by have := en.1; unfold lowState at this;omega
          obtain ⟨y,ev⟩ := (domain_iff (fixedEdge_supported (index_mem idx))).1 en.2
          exact (show n=out from performed) ▸ Ghost.writing path idx src ev b.1 (by unfold H;omega) rep
      | call o =>
        exact False.elim (input_cannot_call o (of_decide_eq_true en))
      | low | «seal» => contradiction
    | @writing s e i l y n path idx src ev pos lt rep =>
      have ib := edge_index_bound idx
      have en := enabled rep ib lt pos active
      cases r with
      | low =>
        exact (show n-1=out from performed) ▸ Ghost.writing path idx src ev (by omega)
          (by have := of_decide_eq_true en;omega) (low_step rep enough)
      | «seal» =>
        have eq : l=(op e.instruction).key e.target := by simpa [idx] using en
        exact (show n=out from performed) ▸ Ghost.output path (index_mem idx) src ev ib (eq ▸ rep)
      | high | choose | call _ => contradiction
    | @output s e i y n path edge src ev ib rep =>
      obtain ⟨_,ht,clean⟩ := program_bounds edge
      have b := key_bounds (op e.instruction) e.target ht
      have en := enabled rep ib b.2.2.2 (by omega) active
      cases r with
      | high =>
        exact (show n-H=out from performed) ▸ Ghost.output path edge src ev
          (Nat.succ_le_of_lt (of_decide_eq_true en)) (high_step rep enough)
      | choose =>
        cases idx : fixedProgram.edges[i]? with
        | none => simp [idx] at en
        | some e' =>
          simp [idx] at en
          have bounds := tag_bounds _ (program_bounds (index_mem idx)).1
          omega
      | call o =>
        obtain ⟨ri,rfl⟩ := dispatch_unique ib (of_decide_eq_true en)
        subst i
        have next := (call_correct ht (fixedEdge_supported edge) ev rep).1 out enough performed
        exact Ghost.input (s := ⟨e.target,y⟩) (.tail path ⟨e,edge,src,rfl,ev⟩) ht (by decide) next
      | low | «seal» => contradiction

/-- Packed boundary at row zero and the source-state column. -/
def initial (s : Configuration Nat) : Mode × Nat := (.high,pack s.counter 0 (lowState s.state))

theorem decode {s t : Configuration Nat} (hs : s.state≤278) (ht : t.state≤278) (hx : 3≤s.counter)
    (hy : 3≤t.counter) (run : Reaches Step (initial s) (initial t)) : MachineRun s t := by
  have b := tag_bounds _ hs
  have g0 : Ghost s (initial s) := .input (.refl s) hs (by decide)
    (represents_pack hx (by decide) (by unfold H;omega))
  have lift {v : Mode × Nat} (r : Reaches Step (initial s) v) : Ghost s v := by
    induction r with
    | refl => exact g0
    | tail _ e ih => exact ghost_step ih e
  have fin := lift run
  have b' := tag_bounds _ ht
  have tgt := represents_pack (i := 0) (l := lowState t.state) hy (by decide) (by unfold H;omega)
  have data := recover tgt (by decide) (by unfold H;omega)
  cases fin with
  | @input u i _ path ub ib rep =>
    have ub' := tag_bounds _ ub
    obtain ⟨ri,cl,_⟩ := recover rep ib (by unfold H;omega)
    have sq : u.state=t.state := by have qc := cl.symm.trans data.2.1; unfold lowState at qc;omega
    have sx : u.counter=t.counter := by unfold Represents at tgt rep; rw [sq,←ri,data.1] at rep; norm_num [base,C,H,last] at tgt rep;omega
    have eq : u=t := by cases u; cases t; congr
    exact eq ▸ path
  | @output u e i y _ path edge src ev ib rep =>
    have kb := key_bounds (op e.instruction) e.target (program_bounds edge).2.1
    have cl := (recover rep ib kb.2.2.2).2.1
    omega

end Planar.Store
