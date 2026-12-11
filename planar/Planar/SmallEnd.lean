import Planar.SmallMachine
import Planar.Undecidable

/-! Mortality reduction for the fixed planar table interpreter. -/

namespace Planar.Small
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Tape
open Planar.Network (play root point_nz)
open Planar.Store (pack lowState)
open LeanWang.Kari.SignedPrimrec
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

/-- Integer matrix denoted by a generator. -/
def value (a : Atom) := blockMatrix a.word

private theorem flat_product (w : List Atom) :
    matrixWordProduct (w.map fun a => (value a).cast) = matrixWordProduct ((expand w).map interpret) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [expand,List.flatMap_cons,List.map_append,matrixWordProduct_append,List.map_cons,matrixWordProduct_cons]
    rw [← show expand w=w.flatMap Atom.word from rfl, ih]
    exact congrArg _ (block_cast a.word)

theorem nonsingular : ∀ m ∈ matrices, m.Nonsingular := by
  intro m hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact block_nonsingular _

private theorem lift {w : List Matrix2} (h : WordOver (matrices.map IntMatrix2.cast) w) :
    ∃ atoms' : List Atom, (∀ a ∈ atoms', valid a) ∧ w=atoms'.map fun a => (value a).cast := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons x w ih =>
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp (h x (by simp))
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨xs,hx,rfl⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    exact ⟨a::xs,fun l hl => (List.mem_cons.mp hl).elim (fun eq => eq.symm ▸ (valid_iff a).2 (List.mem_filter.mp ha).1) (hx l),rfl⟩

/-- Unary length at the boundary of an original machine configuration. -/
def physicalLength (s : Configuration Nat) := pack s.counter 0 (lowState s.state)
/-- Rational line encoding an original machine configuration. -/
def frame (s : Configuration Nat) := point root (physicalLength s) (physicalLength s)

theorem halts_of_action {n : Nat} {xs : List Atom} (valid : ∀ a∈xs,Small.valid a)
    (line : SameLine (play (expand xs) (frame halt)) (frame (initial n))) : SourceMachine.QuotientHalts n := by
  have nz := point_nz root (physicalLength halt) (physicalLength halt)
  have endpoint := (tagged root (physicalLength (initial n)) (physicalLength (initial n))).local
  have inside := allStatesLocal_of_final_local (by decide : 0 < codingPrime) _ nz
    (LocalAt.of_sameLine endpoint (physicalWordAction_nonzero (by decide) _ nz) line)
  have lower : 3≤(initial n).counter := by
    have hp : 0 < 2^n := Nat.two_pow_pos n
    simp [initial,encodeSource,SourceMachine.initialConfiguration,primeCode,primeClock]
    omega
  exact seeded_sound (Store.decode (by decide) (by change 1≤278;decide) (by decide) lower
    (parse (m := .high) ⟨valid,inside,line⟩))

theorem reachable (n : Nat) :
    ProjectivelyReachable (matrices.map IntMatrix2.cast) (frame halt) (frame (initial n)) ↔
      SourceMachine.QuotientHalts n := by
  constructor
  · rintro ⟨w,over,act⟩
    obtain ⟨xs,valid,rfl⟩ := lift over
    rw [flat_product] at act
    have line : SameLine (play (expand xs) (frame halt)) (frame (initial n)) := by
      rw [play,physicalWordAction_eq_product]; exact act
    exact halts_of_action valid line
  · intro h
    obtain ⟨xs,valid,act⟩ := send_run (Store.encode_run (seeded_complete h))
    refine ⟨xs.map (fun a => (value a).cast), ?_, ?_⟩
    · intro m hm
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      have mem := in_basis ((valid_iff a).1 (valid a ha))
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨representative a,mem,by simp [value,representative_word]⟩,rfl⟩
    · rw [flat_product]
      exact physicalWordAction_eq_product codingPrime (expand xs) (frame halt) ▸ act

/-- Integral homogeneous coordinates of a unary boundary. -/
def ivec (n : Nat) : IntVec2 := ⟨P^n+phaseShift root*(1-P^(n+1)),1-P^(n+1)⟩

private theorem ivec_cast (n : Nat) : (ivec n).cast=point root n n := by
  rw [point,phasePoint_eq_integerVector];rfl

private theorem ivec_nonzero (n : Nat) : (ivec n).Nonzero := by
  right
  have nd := one_sub_power_not_dvd codingPrime (n+1) codingPrime_isPrime.1 (by omega)
  exact fun hz => nd (show (P:Int) ∣ _ by change (ivec n).y = 0 at hz; rw [show 1-P^(n+1)=(ivec n).y by rfl,hz]; exact dvd_zero _)

/-- Fixed image of the rank-one query. -/
def startVec := ivec (physicalLength halt)
/-- Input-dependent kernel direction of the rank-one query. -/
def targetVec (n : Nat) := ivec (physicalLength (initial n))
/-- Integer rank-one matrix carrying the input. -/
def query (n : Nat) := integerRankOneMatrix startVec (targetVec n)

theorem mortal_of_reach (ms : List IntMatrix2) (ns : ∀ m ∈ ms,m.Nonsingular) (n : Nat)
    (reach : ProjectivelyReachable (ms.map IntMatrix2.cast) (frame halt) (frame (initial n)) ↔ SourceMachine.QuotientHalts n) : IntegerMortal (query n :: ms) ↔ SourceMachine.U2Halts n := by
  refine (one_integer_rankOne_mortality_iff ms startVec (targetVec n) ns
    (ivec_nonzero _) (ivec_nonzero _)).trans ?_
  exact (show IntegerProjectivelyReachable ms startVec (targetVec n) ↔ SourceMachine.QuotientHalts n by
    simpa only [IntegerProjectivelyReachable,startVec,targetVec,ivec_cast,frame] using reach).trans
    (SourceMachine.quotientHalts_iff_u2Halts n)

theorem mortal_iff (n : Nat) : IntegerMortal (query n :: matrices) ↔ SourceMachine.U2Halts n :=
  mortal_of_reach matrices nonsingular n (reachable n)

private theorem variable_primrec : Primrec query := by
  have powNat : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have old : Primrec (fun n => (initial n).counter) := by
    simpa [initial,encodeSource,SourceMachine.initialConfiguration,primeCode,primeClock] using
      (Primrec.pred.comp (Primrec.nat_mul.comp (powNat.comp (Primrec.const 2) Primrec.id) (Primrec.const 5)))
  have hf : Primrec (fun n => physicalLength (initial n)) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const Store.C) (Primrec.succ.comp old))
      (Primrec.const (Store.base+0*Store.H+lowState 1+1))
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

theorem exclude_decider (ms : List IntMatrix2) (iff_mortal : ∀ n,IntegerMortal (query n :: ms) ↔ SourceMachine.U2Halts n) :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: ms)) := by
  rintro ⟨accepts,h,corr⟩
  apply SourceMachine.LeanWangMortality.mortalityFamily_not_computable_unconditional
  refine ComputablePred.computable_of_manyOneReducible (q := accepts) ?_ h
  refine ⟨query,variable_primrec.to_comp,fun n => ?_⟩
  have rank : (query n).RankOne := integerRankOneMatrix_rankOne (source := startVec) (target := targetVec n)
    (ivec_nonzero _) (ivec_nonzero _)
  rw [corr _ rank, iff_mortal]
  exact Main.mortalityFamily_iff_u2Halts n

theorem no_decider :
    ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
      ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m :: matrices)) :=
  exclude_decider matrices mortal_iff

theorem planar_121 :
    ∃ fixed : List IntMatrix2, fixed.length+1=121 ∧ (∀ m ∈ fixed, m.Nonsingular) ∧
      ¬ ∃ accepts : IntMatrix2 → Prop, ComputablePred accepts ∧
        ∀ m, m.RankOne → (accepts m ↔ IntegerMortal (m::fixed)) :=
  ⟨matrices,count,nonsingular,no_decider⟩

end Planar.Small
