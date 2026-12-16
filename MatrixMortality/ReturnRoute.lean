import MatrixMortality.ReturnGate
import MatrixMortality.ReturnPowers

/-!
# From rational paths to coefficient paths

A route records the necessary tests, not a license to realize any word
passing them. In particular it retains the actual gate and a suffix
witness whenever there are enough toggles to complete an ordinary word.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Subtract a power of the toggle and divide by the physical base. -/
def shave (p : Jet) (e : ℤ) : Jet := fun i => p (i+1)-power e (i+1)

/-- A realizable suffix with its signed budget. -/
def Land {q : ℚ} (g : Dial q) (s : Place q) (b : ℤ) (x : ℚ) :=
  ∃ n : ℕ, n ≤ b ∧ g.Trail s n x

/-- All the data at an exceptional stop. -/
def Halt {q : ℚ} (g : Dial q) (s : Place q) (m : ℕ) (b e : ℤ) (x : ℚ) (p : Jet) :=
  ∃ n : ℕ, e+n ≤ b ∧ ∃ z, g.Gate s n z ∧ x = g.v^e*g.device.jump (g.t+g.d*z) ∧
  ∃ h j, Dial.Face s z h j ∧ Seen p e h ∧ (0 < m → 2*(1-e-p 0*p 9) = j)

/-- A necessary trace at precision m+8. Its budget counts the remaining
letters less the unpaid toggles. -/
def Route {q : ℚ} (g : Dial q) (s : Place q) : ℕ → ℤ → ℤ → ℚ → Jet → Prop
  | 0, _, _, _, _ => True
  | m+1, b, lo, x, p =>
    signed p = true ∧ ∃ e, lo ≤ e ∧ p 0 = turn e ∧ (0 ≤ e → Land g s b x) ∧
    (((e+p 0*p 8 = -1 ∨ e+p 0*p 8 = 1) ∧
        ∃ y, x = g.v^e+q*y ∧ Route g s m (b-2) (e-1) y (shave p e)) ∨
      Halt g s m b e x p)

/-- Cost of one subtraction at a window of size B. -/
def debit (T B : ℕ) := B + 2*reel T (B+5)

/-- A bound for all windows seen on a branch with m comparisons. -/
def ledger (T B : ℕ) : ℕ → ℕ
  | 0 => B
  | m+1 => ledger T (debit T B) m

theorem ledger_ge (T B m : ℕ) : B ≤ ledger T B m := by
  induction m generalizing B with
  | zero => exact le_rfl
  | succ m ih => exact (Nat.le_add_right _ _).trans (ih _)

/-- The two finite scale tests for this census. -/
structure Ready {q : ℚ} (g : Dial q) (s : Place q) (T N B m : ℕ) : Prop where
  /-- Real and local entrance hypotheses. -/
  fit : g.Fit s
  /-- The mask starts with a sufficiently long sequence of ones. -/
  tape : Tape g s T
  /-- Degree-eight comparison. -/
  credit : Credit g s N (ledger T B m)
  /-- Real error after the constant term. -/
  sharp : |q| * ledger T B m ≤ 1/4

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T B m N : ℕ} {p : Jet} {e b lo : ℤ}

theorem Ready.first (a : Ready g s T N B m) : Credit g s N B := by
  have le := ledger_ge T B m
  exact ⟨a.credit.armed,a.credit.perturb,a.credit.floor,fun x ne lim =>
    a.credit.exact x ne (by omega)⟩

theorem Ready.next (a : Ready g s T N B (m+1)) : Ready g s T N (debit T B) m :=
  ⟨a.fit,a.tape,by rw [← ledger]; exact a.credit,by rw [← ledger]; exact a.sharp⟩

theorem Ready.visible (a : Ready g s T N B m) {n : ℕ} (film : Film s B (n+1) x p)
    (ok : signed p = true) : 1/2 ≤ |x| := by
  have head := List.all_eq_true.mp ok 0 (List.mem_range.mpr (by decide))
  have le : (B:ℚ) ≤ ledger T B m := by exact_mod_cast ledger_ge T B m
  exact film.visible a.fit.small ((mul_le_mul_of_nonneg_left le (abs_nonneg _)).trans a.sharp)
    (beq_iff_eq.mp head)

private theorem shave_film (a : Ready g s T N B (m+1))
    (film : Film s B (m+9) x p) (len : m+9 ≤ 37)
    (eq : x = g.v^e+q*y) (par : p 0 = turn e)
    (test : e+p 0*p 8 = -1 ∨ e+p 0*p 8 = 1) :
    Film s (debit T B) (m+8) y (shave p e) := by
  have cap := film.bound 8 (by omega)
  have limit : e.natAbs ≤ B+5 := by
    rcases turn_sign e with h|h <;> rw [par,h] at test <;>
      simp only [neg_mul,one_mul] at test <;> omega
  have pow := (a.tape.power_film a.fit limit).lower a.fit.small len
  have diff := film.sub pow
  rw [eq,add_sub_cancel_left] at diff
  exact diff.strip a.fit.sign.ne (by rw [power_zero,par,sub_self])

theorem Ready.read (a : Ready g s T N B m) (film : Film s B (m+8) x p)
    (len : m+8 ≤ 37) (floor : (m:ℤ)-35 ≤ lo) (run : g.Run s b lo x) :
    Route g s m b lo x p := by
  induction m generalizing B b lo x p with
  | zero => trivial
  | succ m ih =>
    have ok := a.first.signed a.fit film (by omega) run
    have val := a.visible film ok
    obtain ⟨e,le,n,hb,y,f,rfl⟩ := run
    refine ⟨ok,e,le,?_⟩
    have restore : 0 ≤ e → Land g s b (g.v^e*y) := fun he => f.restore he hb rfl
    cases f with
    | reset t =>
      obtain ⟨par,bit⟩ := a.first.reset a.fit t film (by omega) (by omega) val
      obtain ⟨y,eq,tail⟩ := Dial.continueReset a.fit t hb rfl
      have next := shave_film a film len eq par bit
      exact ⟨par,restore,.inl ⟨bit,y,eq,ih a.next next (by omega) (by omega) tail⟩⟩
    | gate edge =>
      obtain ⟨h,j,d,seen,late⟩ := a.first.gate a.fit edge film (by omega) (by omega) val
      exact ⟨seen.parity,restore,.inr ⟨_,hb,_,edge,rfl,h,j,d,seen,fun _ => late (by omega)⟩⟩

end MatrixMortality.ReturnHinge
