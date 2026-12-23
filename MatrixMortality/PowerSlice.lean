import MatrixMortality.SliceColumns
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Generating congruence subgroups with one power in a prescribed entry

The two generation theorems use SquareSieve as an explicit hypothesis.
All congruence subgroups here are mathlib's subgroups of SL₂(ℤ).
-/

namespace MatrixMortality.PowerSlice

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularGroup

variable {N b : ℕ} {g : SL(2, ℤ)} {x y : ℤ} {f h : ℕ → Prop}

theorem Pervasive.mono (hf : Pervasive f) (imp : ∀ i, f i → h i) : Pervasive h := by
  intro j s jp sp
  obtain ⟨r, t, tp, hit⟩ := hf j s jp sp
  exact ⟨r, t, tp, fun k => imp _ (hit k)⟩

theorem Pervasive.and (hf : Pervasive f) (hh : Pervasive h) :
    Pervasive fun i => f i ∧ h i := by
  intro j s jp sp
  obtain ⟨r, t, tp, first⟩ := hf j s jp sp
  obtain ⟨u, v, vp, second⟩ := hh (j + s * r) (s * t) (by omega) (Nat.mul_pos sp tp)
  refine ⟨r + t*u, t*v, Nat.mul_pos tp vp, ?_⟩
  intro k
  rw [show r + t*u + t*v*k = r + t*(u+v*k) by ring]
  refine ⟨first _, ?_⟩
  rw [show j+s*(r+t*(u+v*k)) = j+s*r+s*t*(u+v*k) by ring]
  exact second k

theorem Pervasive.finset {α : Type} (S : Finset α) (p : α → ℕ → Prop)
    (good : ∀ a ∈ S, Pervasive (p a)) : Pervasive fun j => ∀ a ∈ S, p a j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun _ _ _ _ => ⟨0, 1, by decide, by simp⟩
  | insert a S _ ih =>
    have first := good a (Finset.mem_insert_self ..)
    have rest := ih (fun b hb => good b (Finset.mem_insert_of_mem hb))
    exact (first.and rest).mono (fun j hj => by simpa using hj)

/-- The lower shear of step N. -/
def W (N : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (N : ℤ), 1], by simp [Matrix.det_fin_two]⟩

theorem Wpow (N : ℕ) (k : ℤ) :
    (↑(W N ^ k) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * k, 1] := by
  induction k using Int.induction_on with
  | zero => simp [Matrix.one_fin_two]
  | succ i ih =>
    rw [_root_.zpow_add, zpow_one, coe_mul, ih]
    simp [W, mul_add]
  | pred i ih =>
    rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, coe_mul, ih, coe_inv]
    simp [W, Matrix.adjugate_fin_two, mul_add]

theorem Wmem (N : ℕ) : W N ∈ Gamma1 N := by
  rw [Gamma1_mem]
  simp [W]

theorem Tmem (N : ℕ) : ModularGroup.T ∈ Gamma1 N := by simp [ModularGroup.coe_T]

/-- Realize a column walk by left multiplication by a word in the shears. -/
theorem Walk.realize {i : ℕ} {C : ℤ} (past : Walk N (g 0 0) C i x y)
    (init : g 1 0 = (N : ℤ) * C) (H : Subgroup SL(2, ℤ))
    (up : ModularGroup.T ∈ H) (down : W N ∈ H) :
    ∃ w : SL(2, ℤ), w ∈ H ∧ w ∈ Gamma1 N ∧
      (w*g : SL(2, ℤ)) 0 0 = x ∧ (w*g : SL(2, ℤ)) 1 0 = (N : ℤ) * y := by
  induction past with
  | start => exact ⟨1, H.one_mem, (Gamma1 N).one_mem, by rw [one_mul], by rwa [one_mul]⟩
  | top _ move ih =>
    obtain ⟨w, hw, good, top, bottom⟩ := ih
    obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp move
    refine ⟨ModularGroup.T ^ k * w, H.mul_mem (H.zpow_mem up k) hw,
      (Gamma1 N).mul_mem ((Gamma1 N).zpow_mem (Tmem N) k) good, ?_⟩
    rw [mul_assoc, coe_mul, ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_mul, top, bottom, mul_comm]
  | bottom _ move ih =>
    obtain ⟨w, hw, good, top, bottom⟩ := ih
    obtain ⟨k, rfl⟩ := Int.modEq_iff_add_fac.mp move
    refine ⟨W N ^ k * w, H.mul_mem (H.zpow_mem down k) hw,
      (Gamma1 N).mul_mem ((Gamma1 N).zpow_mem (Wmem N) k) good, ?_⟩
    rw [mul_assoc, coe_mul, Wpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two, -coe_mul, top, bottom]
    ring

/-- W together with the lower-left slice Nq of Γ₁(N). -/
def lower (N : ℕ) (q : ℤ) : Subgroup SL(2, ℤ) :=
  Subgroup.closure (insert (W N) {g | g ∈ Gamma1 N ∧ g 1 0 = (N : ℤ)*q})

/-- The subgroup H_q of Bettin et al.: upper-left entry exactly q. -/
def upper (N : ℕ) (q : ℤ) : Subgroup SL(2, ℤ) :=
  Subgroup.closure {g | g ∈ Gamma0 N ∧ g 0 0 = q}

private theorem lowerShears (N : ℕ) (q : ℤ) :
    ModularGroup.T ∈ lower N q ∧ W N ∈ lower N q := by
  have down : W N ∈ lower N q := Subgroup.mem_closure_of_mem (Set.mem_insert ..)
  have up : ModularGroup.T * W N ^ q ∈ lower N q := by
    refine Subgroup.mem_closure_of_mem (Set.mem_insert_of_mem _ ⟨(Gamma1 N).mul_mem
      (Tmem N) ((Gamma1 N).zpow_mem (Wmem N) q), ?_⟩)
    rw [coe_mul, ModularGroup.coe_T, Wpow]
    simp
  exact ⟨((lower N q).mul_mem_cancel_right ((lower N q).zpow_mem down q)).mp up, down⟩

private theorem hasEntry {q : ℤ} (unit : IsCoprime q (N : ℤ)) :
    ∃ a : SL(2, ℤ), a ∈ Gamma0 N ∧ a 0 0 = q := by
  obtain ⟨u, v, h⟩ := unit
  have det : (!![q, -v; (N : ℤ), u]).det = 1 := by
    simp only [Matrix.det_fin_two_of]
    linear_combination h
  refine ⟨⟨_, det⟩, Gamma0_mem.mpr ?_, rfl⟩
  change ((N : ℤ) : ZMod N) = 0
  simp

theorem upperShears {q : ℤ} (unit : IsCoprime q (N : ℤ)) :
    ModularGroup.T ∈ upper N q ∧ W N ∈ upper N q := by
  obtain ⟨a, good, top⟩ := hasEntry unit
  have member : a ∈ upper N q := Subgroup.mem_closure_of_mem ⟨good, top⟩
  have right : a * ModularGroup.T ∈ upper N q := by
    refine Subgroup.mem_closure_of_mem ⟨(Gamma0 N).mul_mem good (Gamma1_in_Gamma0 N (Tmem N)), ?_⟩
    simp [coe_mul, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two, top]
  have left : W N * a ∈ upper N q := by
    refine Subgroup.mem_closure_of_mem ⟨(Gamma0 N).mul_mem (Gamma1_in_Gamma0 N (Wmem N)) good, ?_⟩
    rw [coe_mul]
    simp [W, Matrix.mul_apply, Fin.sum_univ_two, top]
  exact ⟨((upper N q).mul_mem_cancel_left member).mp right,
    ((upper N q).mul_mem_cancel_right member).mp left⟩

private theorem column (good : g ∈ Gamma0 N) :
    ∃ C : ℤ, g 1 0 = (N : ℤ) * C ∧ IsCoprime (g 0 0) ((N : ℤ) * C) := by
  obtain ⟨C, init⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp good)
  refine ⟨C, init, ?_⟩
  rw [← init]
  refine ⟨g 1 1, -(g 0 1), ?_⟩
  have det := (Matrix.det_fin_two _).symm.trans (det_coe g)
  linear_combination det

private theorem oneEntry (good : g ∈ Gamma1 N) :
    g 0 0 ≡ 1 [ZMOD (N : ℤ)] :=
  (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using ((Gamma1_mem N g).mp good).1)

private theorem generators (level : 1 < N) (H : ℕ → Subgroup SL(2, ℤ))
    (each : ∀ g ∈ Gamma1 N, Pervasive fun j => g ∈ H j) :
    Pervasive fun j => Gamma1 N ≤ H j := by
  let : NeZero N := ⟨by omega⟩
  let : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨_, _root_.SpecialLinearGroup.SL2Z_generators, (Set.finite_singleton _).insert _⟩
  obtain ⟨S, full⟩ := (Group.fg_iff_subgroup_fg (Gamma1 N)).mp inferInstance
  have mem : ∀ g ∈ S, g ∈ Gamma1 N := by
    rw [← full]
    exact fun _ hg => Subgroup.mem_closure_of_mem hg
  have packet := Pervasive.finset S (fun g j => g ∈ H j) (fun g hg => each g (mem g hg))
  refine packet.mono ?_
  intro j hj
  rw [← full]
  exact (Subgroup.closure_le _).mpr (fun g hg => hj g hg)

/-- No coprimality assumption on the base. -/
theorem lowerPowers (sieve : SquareSieve) (level : 1 < N) (base : 1 < b) :
    Pervasive fun j => lower N ((b : ℤ)^j) = Gamma1 N := by
  have all : Pervasive fun j => Gamma1 N ≤ lower N ((b : ℤ)^j) := by
    refine generators level _ ?_
    intro g good
    obtain ⟨C, init, cop⟩ := column (Gamma1_in_Gamma0 N good)
    refine (lowerColumn sieve level base cop (oneEntry good)).mono ?_
    rintro j ⟨x, walk⟩
    obtain ⟨up, down⟩ := lowerShears N ((b : ℤ)^j)
    obtain ⟨w, hw, first, -, endCol⟩ := walk.realize init _ up down
    exact ((lower N _).mul_mem_cancel_left hw).mp (Subgroup.mem_closure_of_mem
      (Set.mem_insert_of_mem _ ⟨(Gamma1 N).mul_mem first good, endCol⟩))
  refine all.mono ?_
  intro j hj
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) hj
  rintro g (rfl | ⟨good, -⟩)
  · exact Wmem N
  · exact good

private theorem upperMove (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (coprime : b.Coprime N) (good : g ∈ Gamma0 N) :
    Pervasive fun j => g 0 0 ≡ (b : ℤ)^j [ZMOD (N : ℤ)] → g ∈ upper N ((b : ℤ)^j) := by
  obtain ⟨C, init, cop⟩ := column good
  refine (upperColumn sieve level base cop).mono ?_
  intro j hj compatible
  obtain ⟨y, walk⟩ := hj compatible
  have unit : IsCoprime (b : ℤ) (N : ℤ) := by simpa using coprime
  obtain ⟨up, down⟩ := upperShears (unit.pow_left (m := j))
  obtain ⟨w, hw, first, endCol, -⟩ := walk.realize init _ up down
  exact ((upper N _).mul_mem_cancel_left hw).mp
    (Subgroup.mem_closure_of_mem ⟨(Gamma0 N).mul_mem (Gamma1_in_Gamma0 N first) good, endCol⟩)

private theorem mulEntry {a : SL(2, ℤ)} (good : g ∈ Gamma0 N) :
    (a*g : SL(2, ℤ)) 0 0 ≡ a 0 0 * g 0 0 [ZMOD (N : ℤ)] := by
  refine (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Gamma0_mem.mp good]

/-- The sparse case q = bʲ of Bettin et al., Conjecture 3.1, on a
subprogression inside every infinite progression of positive j. -/
theorem upperPowers (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (coprime : b.Coprime N) :
    Pervasive fun j => Gamma1 N ≤ upper N ((b : ℤ)^j) := by
  refine generators level _ ?_
  intro g good j s jp sp
  have unit : IsCoprime (b : ℤ) (N : ℤ) := by simpa using coprime
  obtain ⟨a, goodA, value⟩ := hasEntry (unit.pow_left (m := j))
  have both := (upperMove sieve level base coprime goodA).and
    (upperMove sieve level base coprime ((Gamma0 N).mul_mem goodA (Gamma1_in_Gamma0 N good)))
  obtain ⟨r, t, tp, hit⟩ := both j (s * N.totient) jp
    (Nat.mul_pos sp (Nat.totient_pos.mpr (by omega)))
  refine ⟨N.totient * r, N.totient * t, Nat.mul_pos (Nat.totient_pos.mpr (by omega)) tp, ?_⟩
  intro k
  rw [show j + s * (N.totient * r + N.totient * t * k) =
    j + s * N.totient * (r + t*k) by ring]
  have repeatBase : (b : ℤ) ^ N.totient ≡ 1 [ZMOD (N : ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient coprime)
  have stable : a 0 0 ≡ (b : ℤ) ^ (j + s * N.totient * (r + t*k)) [ZMOD (N : ℤ)] := by
    rw [value, show s * N.totient * (r + t*k) = N.totient * (s * (r + t*k)) by ring,
      pow_add, pow_mul]
    simpa using ((repeatBase.pow (s * (r+t*k))).mul_left ((b : ℤ)^j)).symm
  have companion : (a*g : SL(2, ℤ)) 0 0 ≡ a 0 0 [ZMOD (N : ℤ)] := by
    have step := mulEntry (a := a) (Gamma1_in_Gamma0 N good)
    simpa using step.trans ((oneEntry good).mul_left (a 0 0))
  exact ((upper N _).mul_mem_cancel_left ((hit k).1 stable)).mp
    ((hit k).2 (companion.trans stable))

private theorem entryPower (good : g ∈ Gamma0 N) (i : ℕ) :
    (g ^ i : SL(2, ℤ)) 0 0 ≡ g 0 0 ^ i [ZMOD (N : ℤ)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact (mulEntry good).trans (ih.mul_right _)

private theorem onlyPowers {q : ℤ} (pos : 0 < N) (unit : IsCoprime q (N : ℤ))
    (period : q ^ N.totient ≡ 1 [ZMOD (N : ℤ)]) (hg : g ∈ upper N q) :
    g ∈ Gamma0 N ∧ ∃ i : ℕ, g 0 0 ≡ q ^ i [ZMOD (N : ℤ)] := by
  induction hg using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨good, entry⟩ := ha
    exact ⟨good, 1, by rw [entry, pow_one]⟩
  | one => exact ⟨(Gamma0 N).one_mem, 0, by simp⟩
  | mul a b _ _ left right =>
    obtain ⟨ga, i, hi⟩ := left
    obtain ⟨gb, j, hj⟩ := right
    exact ⟨(Gamma0 N).mul_mem ga gb, i+j, by
      rw [pow_add]
      exact (mulEntry gb).trans (hi.mul hj)⟩
  | inv a _ prev =>
    obtain ⟨good, i, hit⟩ := prev
    let k := i * (N.totient - 1)
    have back : q^i * q^k ≡ 1 [ZMOD (N : ℤ)] := by
      have live := Nat.totient_pos.mpr pos
      have add : i + k = N.totient * i := by
        rw [mul_comm N.totient, show N.totient = 1 + (N.totient - 1) by omega,
          mul_add, mul_one]
      rw [← pow_add, add, pow_mul]
      simpa using period.pow i
    have cancel : (a⁻¹ : SL(2, ℤ)) 0 0 * a 0 0 ≡ 1 [ZMOD (N : ℤ)] := by
      simpa using (mulEntry (a := a⁻¹) good).symm
    have both := ((hit.mul_left ((a⁻¹ : SL(2, ℤ)) 0 0)).symm.trans cancel).trans back.symm
    refine ⟨(Gamma0 N).inv_mem good, k, cancelMod (unit.pow_left (m := i)) ?_⟩
    rw [mul_comm _ ((a⁻¹ : SL(2, ℤ)) 0 0)]
    exact both

private theorem quotient {a : SL(2, ℤ)} (ha : a ∈ Gamma0 N) (hg : g ∈ Gamma0 N)
    (same : a 0 0 ≡ g 0 0 [ZMOD (N : ℤ)]) : a⁻¹ * g ∈ Gamma1 N := by
  have first : (a⁻¹ * g : SL(2, ℤ)) 0 0 ≡ 1 [ZMOD (N : ℤ)] := by
    simpa using ((mulEntry (a := a⁻¹) hg).trans
      (same.symm.mul_left ((a⁻¹ : SL(2, ℤ)) 0 0))).trans (mulEntry ha).symm
  let w := a⁻¹ * g
  have top : (w 0 0 : ZMod N) = 1 := by
    simpa only [Int.cast_one] using (ZMod.intCast_eq_intCast_iff _ _ _).mpr first
  have bottom : (w 1 0 : ZMod N) = 0 :=
    Gamma0_mem.mp ((Gamma0 N).mul_mem ((Gamma0 N).inv_mem ha) hg)
  refine (Gamma1_mem N w).mpr ⟨top, ?_, bottom⟩
  have det := (Matrix.det_fin_two _).symm.trans (det_coe w)
  simpa [top, bottom] using congrArg (fun n : ℤ => (n : ZMod N)) det

/-- Once the principal part is present, the diagonal character
is the only remaining restriction on the generated group. -/
theorem exactOfFull {q : ℕ} (pos : 0 < N) (coprime : q.Coprime N)
    (full : Gamma1 N ≤ upper N (q : ℤ)) (g : SL(2, ℤ)) :
    g ∈ upper N (q : ℤ) ↔
      g ∈ Gamma0 N ∧ ∃ i : ℕ, g 0 0 ≡ (q : ℤ)^i [ZMOD (N : ℤ)] := by
  have unit : IsCoprime (q : ℤ) (N : ℤ) := by simpa using coprime
  have period : (q : ℤ)^N.totient ≡ 1 [ZMOD (N : ℤ)] := by
    simpa using Int.natCast_modEq_iff.mpr (Nat.ModEq.pow_totient coprime)
  refine ⟨onlyPowers pos unit period, ?_⟩
  rintro ⟨good, i, hi⟩
  obtain ⟨a, ha, value⟩ := hasEntry unit
  have member : a ∈ upper N (q : ℤ) := Subgroup.mem_closure_of_mem ⟨ha, value⟩
  have same : (a ^ i : SL(2, ℤ)) 0 0 ≡ g 0 0 [ZMOD (N : ℤ)] := by
    refine (entryPower ha i).trans ?_
    rw [value]
    exact hi.symm
  have lift := full (quotient ((Gamma0 N).pow_mem ha i) good same)
  exact ((upper N _).mul_mem_cancel_left ((upper N _).inv_mem
    ((upper N _).pow_mem member i))).mp lift

/-- The upper slice generates exactly the largest subgroup permitted
by the level: the upper-left entry runs through the powers of q. -/
theorem upperExact (sieve : SquareSieve) (level : 1 < N) (base : 1 < b)
    (coprime : b.Coprime N) :
    Pervasive fun j => ∀ g : SL(2, ℤ), g ∈ upper N ((b : ℤ)^j) ↔
      g ∈ Gamma0 N ∧ ∃ i : ℕ, g 0 0 ≡ ((b : ℤ)^j)^i [ZMOD (N : ℤ)] := by
  refine (upperPowers sieve level base coprime).mono ?_
  intro j full g
  simpa using exactOfFull (by omega : 0 < N) (coprime.pow_left j)
    (by simpa using full) g

end MatrixMortality.PowerSlice
