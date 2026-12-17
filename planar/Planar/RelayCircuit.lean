import Planar.RelaySources

/-!
# Exact finite control of the unbounded pulse language

This is an equality of languages of prefixes. All inputs are
signed taps in finite lists, or the three terms in the challenge.
No assumption about earlier legal choices appears on the test side.
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)

noncomputable section
open Classical

namespace Trial

variable {g : Scale} {target : ℕ} {x : Grid g target} {p : Plan g target}
  {i t : ℤ}

/-- What a private field reads, using only its list of signed taps. -/
def sample (x : Grid g target) (f : Field g target) (i t : ℤ) :=
  bed i f.val.2 f.val.1 + Spur.load f.val.1.inputs x i t

theorem sample_eq (x : Grid g target) (f : Field g target) (i t : ℤ) :
    sample x f i t = value x f i t := by rw [sample,private_sum,value]

/-- The private tests needed at the current frame and the two
oppositely backed challenge positions. -/
structure Tests (x : Grid g target) (t : ℤ) : Prop where
  privateFields : ∀ (f : Field g target) (i : ℤ), 0 ≤ i → i ≤ 6 → Bit (sample x f i t)
  lower : Bit (x.check t)
  upper : Bit (1+x.check t)

theorem Tests.privatePass (h : Tests x t) : Pass x t := by
  intro f i lo hi
  rw [← sample_eq]
  exact h.privateFields f i lo hi

theorem Tests.checked (h : Tests x t) (safe : Switched x) : x.Checked t :=
  h.privatePass.checked safe (Trigger.equal h.lower h.upper)

/-- A read only depends on the current and earlier frames. -/
theorem sample_before (past : x.Follows p (t+1)) (f : Field g target) (i : ℤ) :
    sample x f i t = sample p.grid f i t := by
  rw [sample,sample,Spur.load,Spur.load]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left ?_))
  intro s mem
  have delay := (inputs_fit mem).2.2.2.1
  rw [Spur.term,Spur.term,past _ _ (t-s.delay) (by omega)]

theorem tests (past : x.Follows p (t+1)) (high : 180*beat ≤ target) : Tests x t := by
  have earlier : x.Follows p t := fun s i u lt => past s i u (by omega)
  have pulse := Grid.impulse_eq earlier (fun _ _ => past _ _ _ (by omega))
  have checked : x.check t = 0 := by
    rw [← p.challenge high t,Grid.check,Grid.check,pulse,pulse,past none 0 t (by omega)]
  refine ⟨?_,.inl checked,.inr (by omega)⟩
  intro f i _ _
  rw [sample_before past,sample_eq]
  exact bits p high f i t

/-- Every certified row extends the actual prefix, preserving
the lookahead from the second frame onwards. -/
theorem Tests.extend {n : ℕ} (h : Tests x n) (safe : Switched x)
    (past : x.Follows p n) (high : 180*beat ≤ target) :
    ∃ q : Plan g target, Grid.Retains p q n ∧ x.Follows q ((n:ℤ)+1) :=
  (h.checked safe).extend past high

/-- No length cutoff. The checks characterize all restrictions
of legal grids to intervals beginning at time zero. -/
theorem circuit (high : 180*beat ≤ target) (safe : Switched x) (n : ℕ) :
    ((∀ s i t, t < 0 → x s i t = 0) ∧ ∀ k : ℕ, k < n → Tests x k) ↔
    ∃ p : Plan g target, x.Follows p n := by
  constructor
  · rintro ⟨blank,pass⟩
    exact Grid.certified high n ⟨blank,fun k lt => (pass k lt).checked safe⟩
  · rintro ⟨a,ok⟩
    refine ⟨?_,fun k lt => tests (p := a) (fun _ _ _ h => ok _ _ _ (by omega)) high⟩
    intro s i t lt
    exact (ok s i t (by omega)).trans (a.dark high s i t lt)

end Trial
end

end Planar.Relay
