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
  · obtain rfl := List.mem_singleton.mp mem
    contradiction
  · obtain ⟨u,t,rfl,ok⟩ := extract edge
    exact ⟨u,ok,k,lt,t,tail⟩

theorem Run.atGate (unit : ¬P ∣ b) (clear : g.Clear a b) (run : g.Run z n (.gate j) a b) :
    (j=.stop ∧ a*g.echo (g.addr z)=g.radix^(g.addr z-1)*b) ∨
    (j=.blade ∧ g.motor.Fired (g.target z) n g.valve a b) := by
  obtain ⟨_,h⟩ := run
  obtain ⟨d,r,lo,hi,eq⟩ := clear
  rcases Machine.decode (m := g.motor) unit ⟨lo,hi⟩ eq h with ⟨endAt,e⟩|⟨j',mem,same,fired⟩|⟨_,edge,_⟩
  · exact .inl ⟨Sum.inl.inj endAt,e⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact .inr ⟨Sum.inl.inj same,fired⟩
  · exact (no_edge edge).elim

theorem Run.scale {s : Int} (run : g.Run z n p a b) (nz : s≠0) : g.Run z n p (s*a) (s*b) := by
  obtain ⟨c,h⟩ := run
  refine ⟨c,Machine.Hit.transfer h (SameLine.symm ?_)⟩
  exact scaled nz (by unfold Graph.num; ring) (by ring)

theorem Can.step (edge : g.Feed q i d p) (ok : -1≤d ∧ d≤1) (eq : a=d*b+g.radix*r)
    (win : g.Can z p r b) : g.Can z (.read q i) a b := by
  intro c
  obtain ⟨t,link,label⟩ := install edge ok c
  exact Machine.encode link label eq (win t)

theorem Can.gate (eq : a=g.radix*r)
    (win : g.Can z (.read .after span) (-r) (b-g.radix^span*r)) :
    g.Can z (.gate .blade) a b := by
  intro _
  refine Machine.issue (m := g.motor) (p := g.valve) List.mem_cons_self (r := r) (by
    change a=g.radix^1*r; rwa [pow_one]) ?_
  simpa only [valve,span,radix,neg_mul,mul_neg,← pow_succ',← sub_eq_add_neg] using win reset

theorem Can.done (g : Scale) (z : Nat) :
    g.Can z (.gate .stop) (g.radix^(g.addr z-1)) (g.echo (g.addr z)) :=
  fun _ => Machine.finish g.motor (g.target z)

end
end Planar.Shuttle.Scale
