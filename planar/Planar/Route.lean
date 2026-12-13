import Planar.Inverse

/-!
# Building a physical word from a pulse trace

A route starts immediately after a pulse. The stored denominator is
the one before any pending subtraction; its argument y is the one
after subtraction. Only pulse distances bigger than four are needed
to build the two intended computations.
-/

namespace Planar.Shuttle.Scale
open Sieve.Calendar
noncomputable section

/-- Unshifted arithmetic coordinates for the constructive direction. -/
def Route (g : Scale) (z : Nat) (s : Band) (x y : Int) :=
  ∃ r, x=g.radix*r ∧ g.Can z (resume s) r (if s.shear then y+x else y)

variable {g : Scale} {z k : Nat} {s j : Band} {q : Mode} {x y u w d : Int}

/-- Pulse at distance k. Its residual is u. -/
theorem Route.read (k : Nat) (high : 4<k) (sign : d=1 ∨ d= -1)
    (rule : advance s ((k:Int)%7) d=some j)
    (head : x=g.radix^k*(d*y+u)) (after : w=if j.shear then y-u else y)
    (tail : g.Route z j u w) : g.Route z s x y := by
  obtain ⟨r,eq,win⟩ := tail
  have prior : (if j.shear then w+u else w)=y := by
    rw [after]
    split <;> simp
  rw [prior] at win
  have event : g.Signal (.cycle s) k d (resume j) := ⟨fun _ => high,.inl ⟨j,rule,rfl⟩⟩
  have pass (i : Nat) (low : i≤k) :
      g.Can z (.read (.cycle s) i) (g.radix^(k-i)*(d*y+u)) y := by
    refine Can.seek (by simp) ?_ sign (by rw [eq]) win
    rw [Nat.add_sub_of_le low]
    exact event
  refine ⟨g.radix^(k-1)*(d*y+u),by rw [← mul_assoc,g.restored (by omega),head],?_⟩
  cases s with
  | split =>
    rw [if_pos (by decide : Band.split.shear=true)]
    refine Can.split (by omega) ?_
    rw [show k-1-2=k-3 by omega,Nat.sub_add_cancel (by omega : 1≤k),← head,add_sub_cancel_right]
    exact pass 3 (by omega)
  | pay => contradiction
  | either | later | one | three => exact pass 1 (by omega)

/-- Choose a delayed split while deleting the kth zero. -/
theorem Can.delay (k : Nat) (ordinary : q≠.cut) (ask : Delay q k)
    (eq : x=g.radix^k*u) (tail : g.Route z .split u (y-u)) :
    g.Can z (.read q 1) (x/g.radix) y := by
  obtain ⟨r,line,out⟩ := tail
  rw [if_pos (by decide : Band.split.shear=true),sub_add_cancel] at out
  have pos := ask.1
  have algebra : x/g.radix=g.radix^(k-1)*(0*y+g.radix*r) := by
    rw [zero_mul,zero_add,← line,eq,← g.restored (by omega : 0<k),mul_assoc,
      Int.mul_ediv_cancel_left _ g.radix_ne]
  rw [algebra]
  refine Can.wait ordinary _ ?_
  rw [Nat.add_sub_of_le (by omega : 1≤k)]
  exact Can.step (.inl ⟨rfl,.inr (.inl ⟨ask,rfl⟩)⟩) (by omega) rfl out

theorem Route.defer (k : Nat) (high : 4<k) (phase : k%7=3)
    (wait : s.wait) (eq : x=g.radix^k*u) (after : w=y-u) (tail : g.Route z .split u w) :
    g.Route z s x y := by
  subst w
  have ask : Delay (.cycle s) k := ⟨high,wait,phase⟩
  refine ⟨x/g.radix,?_,?_⟩
  · exact (Int.mul_ediv_cancel' (eq.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k≠0)) _)).symm
  · have win := Can.delay k (by simp) ask eq tail
    cases s <;> first | contradiction | exact win

end
end Planar.Shuttle.Scale
