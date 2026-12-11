import Planar.Encode

namespace Planar.Network
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Address Tape
open LeanWang.Kari.SignedPrimrec
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Integer matrix denoted by one generator name. -/
def value (a : Atom) := blockMatrix a.word

private theorem cast_block (w : Block) : (blockMatrix w).cast = matrixWordProduct (w.map interpret) := by
  rw [blockMatrix,cast_intMatrixWordProduct,List.map_map]; rfl

private theorem flat_product (w : List Atom) :
    matrixWordProduct (w.map fun a => (value a).cast) = matrixWordProduct ((expand w).map interpret) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [expand,List.flatMap_cons,List.map_append,matrixWordProduct_append,List.map_cons,matrixWordProduct_cons]
    rw [← show expand w=w.flatMap Atom.word from rfl, ih]
    exact congrArg _ (cast_block a.word)

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := by
  intro m hm hz
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  have inv : (matrixWordProduct (a.word.map interpret)).Nonsingular := by
    refine matrixWordProduct_nonsingular (alphabet := a.word.map interpret) ?_ (fun _ h => h)
    intro m hm
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hm
    exact t.matrix_nonsingular (by decide : 0 < codingPrime)
  apply inv
  rw [← cast_block,← IntMatrix2.cast_det]
  exact_mod_cast hz

private theorem lift {w : List Matrix2} (h : WordOver (matrices.map IntMatrix2.cast) w) :
    ∃ atoms' : List Atom, (∀ a ∈ atoms', Admitted a) ∧ w=atoms'.map fun a => (value a).cast := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x w ih =>
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs,hx,rfl⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    exact ⟨a::xs,fun l hl => (List.mem_cons.mp hl).elim (fun eq => eq.symm ▸ (admitted_iff a).2 ha) (hx l),rfl⟩

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (encode halt) (encode (initial n)) ↔
      SourceMachine.QuotientHalts n := by
  constructor
  · rintro ⟨w,over,act⟩
    obtain ⟨xs,valid,rfl⟩ := lift over
    rw [flat_product] at act
    have line : SameLine (play (expand xs) (encode halt)) (encode (initial n)) := by
      rw [play,physicalWordAction_eq_product]; exact act
    have nz := point_nz root (pack halt.state halt.counter) (pack halt.state halt.counter)
    have endpoint := (tagged root (pack (initial n).state (initial n).counter) (pack (initial n).state (initial n).counter)).local
    have inside := allStatesLocal_of_final_local (by decide : 0 < codingPrime) _ nz
      (LocalAt.of_sameLine endpoint (physicalWordAction_nonzero (by decide) _ nz) line)
    exact seeded_sound (decode (by decide) (by change 1≤278; decide) ⟨valid,inside,line⟩)
  · intro h
    obtain ⟨xs,valid,act⟩ := encode_run (seeded_complete h)
    refine ⟨xs.map (fun a => (value a).cast), ?_, ?_⟩
    · intro m hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨a,(admitted_iff a).1 (valid a ha),rfl⟩,rfl⟩
    · rw [flat_product]
      exact physicalWordAction_eq_product codingPrime (expand xs) (encode halt) ▸ act

/-- Integral homogeneous coordinates of a unary boundary. -/
def ivec (n : Nat) : IntVec2 := ⟨P^n+phaseShift root*(1-P^(n+1)),1-P^(n+1)⟩

private theorem ivec_cast (n : Nat) : (ivec n).cast=point root n n := by
  rw [point,phasePoint_eq_integerVector];rfl

private theorem ivec_nonzero (n : Nat) : (ivec n).Nonzero := by
  right
  have nd := one_sub_power_not_dvd codingPrime (n+1) codingPrime_isPrime.1 (by omega)
  exact fun hz => nd (show (P:Int) ∣ _ by change (ivec n).y = 0 at hz; rw [show 1-P^(n+1)=(ivec n).y by rfl,hz]; exact dvd_zero _)

/-- Fixed image vector representing the reverse start. -/
def startVec := ivec (pack halt.state halt.counter)
/-- Kernel direction representing the encoded input. -/
def targetVec (n : Nat) := ivec (pack (initial n).state (initial n).counter)
/-- Rank-one input matrix of the mortality reduction. -/
def query (n : Nat) := integerRankOneMatrix startVec (targetVec n)

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n := by
  refine (one_integer_rankOne_mortality_iff matrices startVec (targetVec n) nonsingular
    (ivec_nonzero _) (ivec_nonzero _)).trans ?_
  exact (show IntegerProjectivelyReachable matrices startVec (targetVec n) ↔ SourceMachine.QuotientHalts n by
    simpa only [IntegerProjectivelyReachable,startVec,targetVec,ivec_cast,encode] using reachable n).trans
    (SourceMachine.quotientHalts_iff_u2Halts n)

private theorem variable_primrec : Primrec query := by
  have powNat : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have old : Primrec (fun n => (initial n).counter) := by
    simpa [initial,encodeSource,SourceMachine.initialConfiguration,primeCode,primeClock] using
      (Primrec.pred.comp (Primrec.nat_mul.comp (powNat.comp (Primrec.const 2) Primrec.id) (Primrec.const 5)))
  have hf : Primrec (fun n => pack (initial n).state (initial n).counter) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const stride) (Primrec.succ.comp old))
      (Primrec.const (bias 1+1))
  have powInt {f : Nat → Nat} (h : Primrec f) : Primrec (fun n => P^f n) := by
    simpa using intOfNat.comp (powNat.comp (Primrec.const codingPrime) h)
  have den := intAdd.comp (Primrec.const (1:Int)) (intNeg.comp (powInt (Primrec.succ.comp hf)))
  have num := intAdd.comp (powInt hf) (intMul.comp (Primrec.const (phaseShift root)) den)
  apply (Primrec.of_equiv_iff PaperTheorem.intMatrixEquiv).mp
  have entries := Primrec.pair (intMul.comp (Primrec.const startVec.x) den)
    (Primrec.pair (intNeg.comp (intMul.comp (Primrec.const startVec.x) num))
      (Primrec.pair (intMul.comp (Primrec.const startVec.y) den)
        (intNeg.comp (intMul.comp (Primrec.const startVec.y) num))))

  refine entries.of_eq fun n => ?_
  simp only [query,integerRankOneMatrix, PaperTheorem.intMatrixEquiv,Equiv.coe_fn_mk,targetVec,ivec,sub_eq_add_neg]
  rfl

theorem no_decider :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: matrices)) := by
  rintro ⟨accepts,h,corr⟩
  apply SourceMachine.LeanWangMortality.mortalityFamily_not_computable_unconditional
  refine ComputablePred.computable_of_manyOneReducible (q := accepts) ?_ h
  refine ⟨query,variable_primrec.to_comp,fun n => ?_⟩
  have rank : (query n).RankOne := integerRankOneMatrix_rankOne (source := startVec) (target := targetVec n)
    (ivec_nonzero _) (ivec_nonzero _)
  rw [corr _ rank, mortal_iff]
  exact Main.mortalityFamily_iff_u2Halts n

theorem planar_502 :
    ∃ fixed : List IntMatrix2, fixed.length+1=502 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,no_decider⟩

end Planar.Network
