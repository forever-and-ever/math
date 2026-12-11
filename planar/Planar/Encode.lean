import Planar.Decode

namespace Planar.Network
open Mortality Mortality.OneCounter Mortality.Compiler FixedAllocation FixedForward Tape Address
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Projective reachability by admitted generator names. -/
def Sends (s t : Vec2) := ∃ w : List Atom, (∀ a ∈ w, Admitted a) ∧ SameLine (play (expand w) s) t

theorem Sends.refl (s : Vec2) : Sends s s := ⟨[],by simp,SameLine.refl _⟩

theorem Sends.thenDo {s t u : Vec2} (h : Sends s t) (k : Sends t u) : Sends s u := by
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨b,hb,pb⟩ := k
  refine ⟨a++b,fun l hl => (List.mem_append.mp hl).elim (ha l) (hb l), ?_⟩
  exact (show expand (a++b)=expand a++expand b by simp [expand]) ▸
    physicalWordAction_append_sameLine _ _ _ pa pb

theorem send {a : Atom} (ok : Admitted a) {s t : Vec2} (h : SameLine (play a.word s) t) : Sends s t := by
  exact ⟨[a],by simpa using ok,by simpa [expand] using h⟩

theorem turns {d : Nat} (hd : d ∈ [1,2,3]) (k r n : Nat) :
    Sends (point (scan d) (k*(d*stride)+r) n) (point (scan d) r n) := by
  induction k with
  | zero => simpa using Sends.refl (point (scan d) r n)
  | succ k ih =>
    let period := d*stride
    have eq : (k+1)*period+r-period=k*period+r := by rw [Nat.succ_mul];omega
    have drop := (zeros (scan d) ((k+1)*period+r) n period (scanFacts hd).2.1).1
      (by rw [Nat.succ_mul];omega)
    exact (send (.turn hd) (eq ▸ drop)).thenDo ih

theorem send_jump {e : Edge Nat} {j n : Nat} (he : e ∈ fixedProgram.edges) (hj : j ∈ residues e.instruction)
    (enough : skip e ≤ n) :
    Sends (point (scan (modulus e.instruction)) (exitZeros e.source j) n)
      (point (input (core e.instruction)) (n-skip e) (n-skip e)) := by
  let q := scan (modulus e.instruction)
  let t := input (core e.instruction)
  let k := exitZeros e.source j
  have bound := (scanFacts (mode_mem (fixedEdge_supported he))).2.1
  have z := (zeros q k n k bound).1 (Nat.le_refl _)
  rw [Nat.sub_self] at z
  exact send (.jump he hj) (physicalWordAction_append_sameLine _ _ _
    (physicalWordAction_append_sameLine _ _ [letter q t 1 0 0] z (marker q t n))
    ((shifts t n _ (input_bound _)).1 enough))

private theorem drain (z n : Nat) : Sends (point growScan z n) (point A.two.output n n) := by
  induction z with
  | zero => exact send .growEnd (marker _ _ _)
  | succ z ih => exact (send .growLoop (zero _ _ _ _)).thenDo ih

private theorem send_arith {a : A} {x y : Nat} (hx : 4≤x) (hy : 4≤y) (ev : run a.op x y) :
    Sends (point a.input x x) (point a.output y y) := by
  obtain ⟨w,over,h⟩ := core_witness hx hy ev
  refine ⟨w.map (.localOp a), ?_, by simpa only [expand_core] using h⟩
  intro l hl
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
  exact .localOp a (over t ht)

private theorem send_routine {k : Core} {x y : Nat} (hx : 4≤x) (hy : 4≤y+1) (ev : run k x (y+1)) :
    Sends (point (input k) x x) (point root y y) := by
  have back (a : A) : Sends (point a.output (y+1) (y+1)) (point root y y) := send (.back a) (shrink _ _ _)
  cases k with
  | half => exact (send_arith (a := .half) hx hy ev).thenDo (back _)
  | third => exact (send_arith (a := .third) hx hy ev).thenDo (back _)
  | two => exact (send_arith (a := .two) hx hy ev).thenDo (back _)
  | three => exact (send_arith (a := .three) hx hy ev).thenDo (back _)
  | grow =>
    cases x with
    | zero => omega
    | succ x =>
      have eq : x+1+(stride+1)=y+1 := by change y+1=x+1+stride+1 at ev; omega
      exact (send .growStart (grow growSource growScan x (stride+1))).thenDo
        ((drain x _).thenDo (eq.symm ▸ back A.two))

/-- Boundary point of a logical machine configuration. -/
def encode (c : Configuration Nat) := point root (pack c.state c.counter) (pack c.state c.counter)

theorem encode_step {s t : Configuration Nat} (h : Guarded s t) : Sends (encode s) (encode t) := by
  obtain ⟨⟨e,he,src,dst,ev⟩,hx,hy⟩ := h
  obtain ⟨hs,ht,clean⟩ := program_bounds he
  have supp := fixedEdge_supported he
  let d := modulus e.instruction
  let j := s.counter%d
  let n := pack e.source s.counter
  let k := s.counter/d
  have mode := mode_mem supp
  have residue := legal_residue supp ev
  have enough := call_complete hs ht supp hx clean ev
  have eq : n-1 = k*(d*stride)+exitZeros e.source j := by
    have hdiv := Nat.div_add_mod' s.counter d
    change (s.counter/d)*d+j=s.counter at hdiv
    simp only [n,pack,stride,bias,k,exitZeros] 
    rw [← Nat.mul_assoc]
    omega
  have pos := pack_positive e.source s.counter hs
  have entry : SameLine (play (Atom.entry d).word (point root n n)) (point (scan d) (n-1) n) := by
    conv_lhs => arg 2; arg 2; rw [show n=n-1+1 by omega]
    exact zero _ _ _ _
  have rawHigh : 4 ≤ n-skip e := by
    generalize inst : e.instruction=op at supp
    cases supp <;> simp [n,skip,inst,pack,bias,stride] <;> omega
  have outHigh : 4≤pack e.target t.counter+1 := by simp [pack,bias,stride]; omega
  have path := (send (.entry mode) entry).thenDo
    ((eq.symm ▸ turns mode k (exitZeros e.source j) n).thenDo
      ((send_jump he residue enough.1).thenDo (send_routine rawHigh outHigh enough.2)))
  simpa only [encode, ← src, ← dst] using path

theorem encode_run {s t : Configuration Nat} (h : Reaches Guarded s t) : Sends (encode s) (encode t) := by
  induction h with
  | refl => exact Sends.refl _
  | tail _ edge ih => exact ih.thenDo (encode_step edge)

end Planar.Network
