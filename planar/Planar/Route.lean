import Planar.Inverse

/-! # Synthesizing block words from pulses and reflections -/

namespace Planar.Shuttle.Scale
open Sieve Calendar
noncomputable section
variable {g : Scale} {z k i j : Nat} {p : Place} {q : Mode} {s : Band}
  {x y v r u : R} {d : Int}

/-- A continuation with the current position already consumed. -/
def Path (g : Scale) (z : Nat) (q : Mode) (x y : R) :=
  ∃ r, x=g.radix*r ∧ g.Can z (.read q 1) r y

/-- A continuation after the obligatory reflection. -/
def AfterReflection (g : Scale) (z : Nat) (x y : R) :=
  ∃ r, x=g.radix^span*r ∧ g.Can z (.read .after span) (-r) (y-x)

theorem Path.pulse (k : Nat) (edge : g.Signal q k d p) (ok : d=1 ∨ d= -1)
    (head : x=g.radix^k*(d*y+g.radix*r)) (tail : g.Can z p r y) :
    g.Path z q x y := by
  have pos : 1≤k := by have := edge.1; omega
  refine ⟨g.radix^(k-1)*(d*y+g.radix*r),by rw [← mul_assoc,g.restored pos,head],?_⟩
  exact Can.seek (by rw [Nat.add_sub_of_le pos]; exact edge) ok rfl tail

theorem Path.read (k : Nat) {q' : Mode} (edge : g.Signal q k d (.read q' 1))
    (ok : d=1 ∨ d= -1) (head : x=g.radix^k*(d*y+u))
    (tail : g.Path z q' u y) : g.Path z q x y := by
  obtain ⟨r,eq,win⟩ := tail
  exact pulse k edge ok (eq ▸ head) win

theorem Can.expose (ask : Delay q j) (le : i≤j)
    (eq : x=g.radix^(j-i+2)*u) (win : g.Can z (.read .after span) (-u) (y-g.radix^span*u)) :
    g.Can z (.read q i) x y := by
  rw [eq,pow_add,mul_assoc]
  refine wait _ ?_
  rw [Nat.add_sub_of_le le]
  refine step (.inl ⟨rfl,.inr ⟨ask,rfl⟩⟩) (by omega) (r := g.radix*u)
    (by ring) (gate rfl win)

private theorem fire_time (i k : Nat) : i+k+1-1+2+1=i+(k+3) := by omega

theorem Path.reflectAt (t : Nat) (ask : Delay q (t+beat+1)) (eq : x=g.radix^t*u)
    (tail : g.AfterReflection z u y) : g.Path z q x y := by
  obtain ⟨r,rfl,win⟩ := tail
  refine ⟨_,?_,Can.expose ask (by omega) rfl win⟩
  rw [eq,← mul_assoc,← mul_assoc,← pow_add,← pow_succ',fire_time,span]

theorem AfterReflection.read (k : Nat) {q' : Mode} (high : 4*beat<k) (rule : Exit k d (.read q' 1))
    (sign : d=1 ∨ d= -1) (head : x=g.radix^k*v) (change : -v=d*(y-x)+u)
    (tail : g.Path z q' u (y-x)) : g.AfterReflection z x y := by
  have room : span≤k := by have := beat_pos; unfold span; omega
  obtain ⟨r,eq,win⟩ := tail
  refine ⟨g.radix^(k-span)*v,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le room,head],?_⟩
  rw [← mul_neg]
  exact Can.seek (by rw [Nat.add_sub_of_le room]; exact ⟨high,rule⟩) sign (eq ▸ change) win

theorem Path.once (tail : g.AfterReflection z x y) : g.Path z (.cycle .reflection) x y :=
  reflectAt 0 (.inr (.inr (.inl ⟨rfl,by rw [Nat.zero_add]⟩))) (by rw [pow_zero,one_mul]) tail

theorem Path.reflectAndRead {w : R} {q' : Mode} (k : Nat) (high : 4*beat<k)
    (rule : Exit k d (.read q' 1)) (ok : d=1 ∨ d= -1)
    (head : x=g.radix^k*v) (den : w=y-x) (change : -v=d*w+u) (tail : g.Path z q' u w) :
    g.Path z (.cycle .reflection) x y :=
  once (AfterReflection.read k high rule ok head (den ▸ change) (den ▸ tail))

theorem Path.delayed (k : Nat) (wait : Wait q k) (eq : x=g.radix^k*u)
    (tail : g.AfterReflection z u y) : g.Path z q x y := by
  have ask : Delay q (k+beat+1) := by
    refine .inr (.inr (.inr ⟨by omega,?_⟩))
    rwa [show k+beat+1-(beat+1)=k by omega]
  exact reflectAt k ask eq tail

end
end Planar.Shuttle.Scale
