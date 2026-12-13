import Planar.Motor

/-! # Transporting the compiler theorem through the finite clock -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

/-- Some incoming color has a successful continuation of this length or less. -/
def Run (g : Scale) (z n : Nat) (p : Place) (a b : Int) :=
  ∃ c, g.motor.Run (g.target z) n (g.face p c) a b

/-- Every incoming color has a successful continuation. -/
def Can (g : Scale) (z : Nat) (p : Place) (a b : Int) :=
  ∀ c, g.motor.Can (g.target z) (g.face p c) a b

/-- A signal whose current digit is in the exact window of the compiler. -/
def Clear (g : Scale) (a b : Int) := ∃ d r, -100≤d ∧ d≤100 ∧ a=d*b+g.radix*r

variable {g : Scale} {z n k i : Nat} {q : Mode} {j : Gate} {p : Place} {a b d v r : Int}

theorem Run.relax (run : g.Run z k p a b) (le : k≤n) : g.Run z n p a b := by
  obtain ⟨c,h⟩ := run
  exact ⟨c,Machine.Hit.weaken h le⟩

theorem Run.next (unit : ¬P ∣ b) (small : -100 ≤ d ∧ d ≤ 100) (eq : a=d*b+g.radix*r)
    (run : g.Run z n (.read q i) a b) :
    ∃ out, g.Feed q i d out ∧ ∃ k<n, g.Run z k out r b := by
  obtain ⟨c,h⟩ := run
  rcases Machine.decode (m := g.motor) unit small eq h with ⟨bad,_⟩|⟨p,mem,bad,_⟩|⟨w,edge,rfl,k,lt,tail⟩
  · contradiction
  · obtain ⟨_,_,rfl⟩ := named mem
    contradiction
  · obtain ⟨u,t,rfl,ok⟩ := extract edge
    exact ⟨u,ok,k,lt,t,tail⟩

theorem Run.atGate (unit : ¬P ∣ b) (clear : g.Clear a b) (run : g.Run z n (.gate j) a b) :
    (j=.stop ∧ a*g.backing z=g.radix^(z+g.shift-1)*b) ∨
    (j≠.stop ∧ g.motor.Fired (g.target z) n (g.valve j) a b) := by
  obtain ⟨_,h⟩ := run
  obtain ⟨d,r,lo,hi,eq⟩ := clear
  rcases Machine.decode (m := g.motor) unit ⟨lo,hi⟩ eq h with ⟨endAt,e⟩|⟨p,mem,same,fired⟩|⟨_,edge,_⟩
  · exact .inl ⟨Sum.inl.inj endAt,e⟩
  · obtain ⟨j',ne,rfl⟩ := named mem
    obtain rfl : j=j' := Sum.inl.inj same
    exact .inr ⟨ne,fired⟩
  · exact (no_edge edge).elim

theorem Run.openGate (unit : ¬P ∣ b) (ne : j≠.stop) (eq : a=g.radix^(g.skip j)*r)
    (run : g.Run z n (.gate j) a b) :
    ∃ k<n, g.Run z k (land j) r (b+g.radix*g.weight j*r) := by
  have clear : g.Clear a b := by
    have div : g.radix ∣ a := eq.symm ▸ dvd_mul_of_dvd_left
      (dvd_pow_self _ (g.skip_pos j).ne') _
    obtain ⟨x,h⟩ := div
    exact ⟨0,x,by decide,by decide,by rw [h,zero_mul,zero_add]⟩
  rcases run.atGate unit clear with ⟨bad,_⟩|⟨_,fire⟩
  · exact (ne bad).elim
  obtain ⟨k,lt,next⟩ := fire.next r eq
  exact ⟨k,lt,reset,next⟩

theorem Run.room (unit : ¬P ∣ b) (ne : j≠.stop) (clear : g.Clear (g.radix^k*v) b)
    (first : ¬P ∣ v) (run : g.Run z n (.gate j) (g.radix^k*v) b) : g.skip j≤k := by
  rcases run.atGate unit clear with ⟨bad,_⟩|⟨_,fire⟩
  · exact (ne bad).elim
  · exact clearance first fire.fit

theorem Can.step (edge : g.Feed q i d p) (ok : -1≤d ∧ d≤1) (eq : a=d*b+g.radix*r)
    (win : g.Can z p r b) : g.Can z (.read q i) a b := by
  intro c
  obtain ⟨t,link,label⟩ := install edge ok c
  exact Machine.encode link label eq (win t)

theorem Can.gate (ne : j≠.stop) (eq : a=g.radix^(g.skip j)*r)
    (win : g.Can z (land j) r (b+g.radix*g.weight j*r)) :
    g.Can z (.gate j) a b :=
  fun _ => Machine.issue (m := g.motor) (p := g.valve j) (listed ne) eq (win reset)

theorem Can.done (g : Scale) (z : Nat) :
    g.Can z (.gate .stop) (g.radix^(z+g.shift-1)) (g.backing z) :=
  fun _ => Machine.finish g.motor (g.target z)

end
end Planar.Shuttle.Scale
