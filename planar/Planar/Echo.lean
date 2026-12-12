import Planar.Charge

/-!
# Excluding the two-term exit

Let X and Y be the two powers after payment, X earlier than Y. The
loaded fraction is X/(1−X) − Y/((1−X)(1−X+Y)). Ordinary X pulses
can travel through the table, but the first Y pulse falls off their
grid. A common delimiter before Y is the only possible escape.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape

variable {r : Ribbon} {t : Test} {i k a b n : Nat}

/-- No simultaneous delimiter before the second power. -/
def Separated (r : Ribbon) (a b : Nat) :=
  ∀ j, 0<j → j≤b → a ∣ j → ¬r.size ∣ j

private theorem reject {x : Int} (unit : ¬P ∣ (1-Z^(a+1))*x)
    (base : Z ∣ x-1) (phase : 9 ∣ a+1) (miss : b%9=1)
    (apart : r.Separated (a+1) b) {z w : Nat} (count : a+1 ∣ i+z+1)
    (time : i+w+1=b)
    (run : r.Visiting t k i (Z^z*x-Z^w) ((1-Z^(a+1))*x)) : False := by
  induction w generalizing i z with
  | zero =>
    have grid := phase.trans count
    have pos : 0<z := by omega
    have low : Z ∣ Z^z*x-Z^0-(-1)*((1-Z^(a+1))*x) := by
      rw [show Z^z*x-Z^0-(-1)*((1-Z^(a+1))*x)=Z^z*x+(x-1)-Z^(a+1)*x by ring]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ pos.ne') _) base)
        (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
    obtain ⟨u,eq⟩ := low
    have h := (run.test unit (d := -1) (u := u) (sub_eq_iff_eq_add'.mp eq) (by decide) (by decide)).1
    contradiction
  | succ w ih =>
    cases z with
    | succ z =>
      refine ih (i := i+1) (z := z) ?_ (by omega)
        (run.advance unit (d := 0) (by rw [pow_succ',pow_succ' Z w]; ring) (.inl rfl))
      rwa [show i+1+z+1=i+z.succ+1 by omega]
    | zero =>
      rw [Nat.add_zero] at count
      have eq : Z^0*x-Z^(w+1)=1*((1-Z^(a+1))*x)+Z*(Z^a*x-Z^w) := by
        rw [pow_succ' Z a,pow_succ' Z w]; ring
      have ok := (run.test unit eq (by decide) (by decide)).2
      have no := mt (r.delimiter i).mp (apart (i+1) (by omega) (by omega) count)
      have free : r.cell i=.free := by
        cases h : r.cell i <;> first | rfl | contradiction
      refine ih (i := i+1) (z := a) ?_ (by omega)
        (run.advance unit eq (.inr ⟨rfl,free⟩))
      rw [Nat.add_assoc]; exact dvd_add count (dvd_refl _)

theorem echo (load : t.board.load=r.load) (phase : 9 ∣ a+1) (miss : (b+1)%9=1)
    (apart : r.Separated (a+1) (b+1))
    (hit : Hit t k [] (t.board.load.act (ray 1 (Z^(a+1)-Z^(b+1)) 1))) : False := by
  let x := 1-Z*(Z^a-Z^b)
  have base : Z ∣ x-1 := ⟨-(Z^a-Z^b),by unfold x; ring⟩
  have safe : ¬P ∣ x := fun bad => (by decide : ¬P ∣ (1:Int))
    ((dvd_sub_right bad).mp (block_low base))
  have unit : ¬P ∣ (1-Z^(a+1))*x :=
    fun bad => safe ((codingPrime_isPrime.int_dvd_mul bad).resolve_left (unit_period a))
  have nz : 1-Z^(a+1)≠0 := fun eq => unit_period a (eq ▸ dvd_zero _)
  rw [pow_succ',pow_succ' Z b,← mul_sub] at hit
  obtain ⟨c,h,ok,guard,run⟩ := begin load hit
  refine reject (k := k) (t := t) unit base phase miss apart
    (i := 0) (z := a) (w := b) (by simp) (by simp) ⟨c,h,ok,guard,run.transfer ?_⟩
  rw [frame,frame]
  refine (scaled nz ?_ ?_).symm
  · unfold num x; rw [pow_succ']; ring
  · ring

end Planar.Sieve.Ribbon
