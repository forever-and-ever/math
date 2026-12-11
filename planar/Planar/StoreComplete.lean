import Planar.StoreSound

/-! Compile guarded machine steps into packed-program transitions. -/

namespace Planar.Store
open Mortality Mortality.OneCounter Mortality.Compiler FixedForward Network
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- A valid packed transition with enough zeros to realize it physically. -/
def Emission (s t : Mode × Nat) : Prop :=
  ∃ r : R, s.1=r.src ∧ t.1=r.dst ∧ r.mask.allowed (s.2%period)=true ∧
    r.fee≤s.2 ∧ r.exec (s.2-r.fee) t.2 ∧ 0<s.2 ∧
    (∀ o, r=.call o → 4≤s.2-r.fee ∧ 4≤t.2+1)

theorem pack_big {x i l : Nat} (hx : 4≤x) (hi : i≤last) (hl : l<H) : 4≤pack x i l := by
  unfold pack; norm_num [base,C,H,last] at *;omega

private theorem allow {r : R} {x i l : Nat} (hx : 4≤x) (hi : i≤last) (hl : l<H) (pos : 0<l)
    (h : (match r with
    | .high => decide (i<last) | .low => decide (l<H-1)
    | .choose => (fixedProgram.edges[i]?).any fun e =>
        l==lowState e.source && domain e.instruction ((x+1)%30)
    | .seal => (fixedProgram.edges[i]?).any fun e => l==(op e.instruction).key e.target
    | .call o => decide ((9*i+l)%Q=9*last+o.color)) = true) :
    r.mask.allowed (pack x i l%period)=true := by
  have rep := represents_pack (by omega : 3≤x) hi hl
  obtain ⟨ri,cl,da⟩ := recover rep hi hl
  apply (allowed_iff r rep hi hl pos).2
  cases r with
  | call o => simpa [R.test,beq_iff_eq] using ((call_residue rep o).2 (of_decide_eq_true h))
  | high | low | choose | «seal» => simpa [R.test,ri,cl,da,and_assoc] using h

private theorem climb {x i j l : Nat} (hx : 4≤x) (hi : i≤j) (hj : j≤last) (hl : l<H) (pos : 0<l) :
    Reaches Emission (.high,pack x i l) (.high,pack x j l) := by
  induction j,hi using Nat.le_induction with
  | base => exact .refl _
  | succ j h ih =>
    have h' : j<last := by omega
    refine .tail (ih (by omega)) ⟨.high,rfl,rfl,allow hx (by omega) hl pos (decide_eq_true h'),?_,?_,by have := pack_big hx (Nat.le_of_lt h') hl;omega,by simp⟩
    · change H≤pack x j l; unfold pack; norm_num [C,base,last,H] at *;omega
    · change pack x j l-H=pack x (j+1) l; unfold pack; norm_num [C,base,last,H] at *;omega

private theorem write {x i l k : Nat} (hx : 4≤x) (hi : i≤last) (lo : l≤k) (hk : k<H) (pos : 0<l) :
    Reaches Emission (.low,pack x i l) (.low,pack x i k) := by
  induction k,lo using Nat.le_induction with
  | base => exact .refl _
  | succ k h ih =>
    have h' : k<H-1 := by omega
    refine .tail (ih (by omega)) ⟨.low,rfl,rfl,allow hx hi (by omega) (by omega) (decide_eq_true h'),?_,?_,by have := pack_big hx hi (show k<H by omega);omega,by simp⟩
    · change 1≤pack x i k; unfold pack; norm_num [C,base,last,H] at *;omega
    · change pack x i k-1=pack x i (k+1); unfold pack; norm_num [C,base,last,H] at *;omega

theorem encode_step {s t : Configuration Nat} (step : Guarded s t) :
    Reaches Emission (initial s) (initial t) := by
  obtain ⟨⟨e,mem,src,dst,ev⟩,hx,hy⟩ := step
  obtain ⟨i,idx⟩ := List.mem_iff_getElem?.mp mem
  have ib := edge_index_bound idx
  have eb := program_bounds mem
  have b := tag_bounds _ eb.1
  have kb := key_bounds (op e.instruction) e.target eb.2.1
  have supp := fixedEdge_supported mem
  let k := (op e.instruction).key e.target
  let l := lowState e.source
  have hl : l<H := by unfold H l;omega
  have domainOK := (domain_iff supp).2 ⟨_,ev⟩
  have one := climb hx (Nat.zero_le i) ib hl b.1
  have two : Emission (.high,pack s.counter i l) (.low,pack s.counter i l) :=
    ⟨.choose,rfl,rfl,allow hx ib hl b.1 (by simp [idx,l,domainOK]),Nat.zero_le _,Nat.sub_zero _,by have := pack_big hx ib hl;omega,by simp⟩
  have three := write hx ib (show l≤k by dsimp [l,k];omega) kb.2.2.2 b.1
  have kpos : 0<k := by dsimp [k];omega
  have four : Emission (.low,pack s.counter i k) (.high,pack s.counter i k) :=
    ⟨.seal,rfl,rfl,allow hx ib kb.2.2.2 kpos (by simp [idx,k]),Nat.zero_le _,Nat.sub_zero _,Nat.lt_of_lt_of_le (by decide : 0<4) (pack_big hx ib kb.2.2.2),by simp⟩
  have five := climb hx ib (Nat.le_refl _) kb.2.2.2 kpos
  have rep := represents_pack (by omega : 3≤s.counter) (Nat.le_refl last) kb.2.2.2
  have cost := (call_correct eb.2.1 supp ev rep).2 hx hy
  have six : Emission (.high,pack s.counter last k) (.high,pack t.counter 0 (lowState e.target)) :=
    ⟨.call (op e.instruction),rfl,rfl,allow hx (Nat.le_refl last) kb.2.2.2 kpos
      (decide_eq_true (dispatch_key _ _)),cost.1,cost.2.2,Nat.lt_of_lt_of_le (by decide : 0<4) (pack_big hx (Nat.le_refl last) kb.2.2.2),
      by intro _ _; exact ⟨cost.2.1,Nat.le_trans (pack_big hy (i := 0) (by decide) (l := lowState e.target) (by have := tag_bounds _ eb.2.1;unfold H;omega)) (Nat.le_succ _)⟩⟩
  simpa only [initial,←src,←dst] using ((((one.tail two).trans three).tail four).trans five).tail six

theorem encode_run {s t : Configuration Nat} (h : Reaches Guarded s t) :
    Reaches Emission (initial s) (initial t) := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact ih.trans (encode_step e)

end Planar.Store
