import Planar.Motor

/-! # Transporting the compiler theorem through the finite clock -/

namespace Planar.Shuttle.Scale
open Prism Mortality Compiler Tape Sieve
noncomputable section

/-- Unique physical destination after a negative pulse. -/
def target (g : Scale) (n : Nat) : Goal (Vertex g) :=
  ⟨.inl .stop,ratio (g.radix^(g.addr n-1)) (echo_low (g := g) (g.addr_pos n)).one,
    cap_ratio (g.power _) (echo_low (g := g) (g.addr_pos n)).room.large (by norm_num)⟩

/-- Color for states reached without writing a digit. -/
def reset : Color := (0,false)

/-- Two affine letters and a single reflection. -/
def motor (g : Scale) : Machine (Vertex g) :=
  ⟨g.engine,.inl .reflection,g.face (.read .after span) reset,beat+2,by omega⟩

/-- Some incoming color has a successful continuation of this length or less. -/
def Run (g : Scale) (z n : Nat) (p : Place) (a b : R) :=
  ∃ c, g.motor.Run (g.target z) n (g.face p c) a b

/-- Every incoming color has a successful continuation. -/
def Can (g : Scale) (z : Nat) (p : Place) (a b : R) :=
  ∀ c, g.motor.Can (g.target z) (g.face p c) a b

/-- A signal whose current digit is in the exact window of the compiler. -/
def Clear (g : Scale) (a b : R) :=
  ∃ d : Int, ∃ r, -100≤d ∧ d≤100 ∧ |r|≤50000000 ∧ a=d*b+g.radix*r

variable {g : Scale} {z n k i : Nat} {q : Mode} {j : Gate} {p : Place} {a b r : R} {d : Int}

theorem Run.relax (run : g.Run z k p a b) (le : k≤n) : g.Run z n p a b := by
  obtain ⟨c,u,h⟩ := run
  exact ⟨c,u,Machine.Read.weaken h le⟩

theorem Run.next (den : g.Tone b 1 20000) (light : |r|≤50000000)
    (small : -100 ≤ d ∧ d ≤ 100) (eq : a=d*b+g.radix*r)
    (run : g.Run z n (.read q i) a b) :
    ∃ out, g.Feed q i d out ∧ ∃ k<n, g.Run z k out r b := by
  obtain ⟨c,h⟩ := run
  rcases Machine.decode (m := g.motor) small light den.large eq h with ⟨bad,_⟩|⟨bad,_⟩|⟨w,edge,rfl,k,lt,tail⟩
  · contradiction
  · contradiction
  · obtain ⟨u,t,rfl,ok⟩ := extract edge
    exact ⟨u,ok,k,lt,t,tail⟩

theorem Run.atGate (den : g.Tone b 1 20000) (clear : g.Clear a b) (run : g.Run z n (.gate j) a b) :
    (j=.stop ∧ a*g.echo (g.addr z)=g.radix^(g.addr z-1)*b) ∨
    (j=.reflection ∧ g.motor.Fired (g.target z) n a b) := by
  obtain ⟨_,h⟩ := run
  obtain ⟨d,r,lo,hi,light,eq⟩ := clear
  rcases Machine.decode (m := g.motor) ⟨lo,hi⟩ light den.large eq h with ⟨endAt,e⟩|⟨same,fired⟩|⟨_,edge,_⟩
  · refine .inl ⟨Sum.inl.inj endAt,?_⟩
    rw [e,mul_right_comm _ b]
    exact congrArg (· * b) (restore _ (echo_low (g := g) (g.addr_pos z)).one)
  · exact .inr ⟨Sum.inl.inj same,fired⟩
  · exact (no_edge edge).elim

theorem Run.scale {s : R} (run : g.Run z n p a b) (u : IsUnit s) : g.Run z n p (s*a) (s*b) := by
  obtain ⟨c,v,hit⟩ := run
  refine ⟨c,u.mul v,?_⟩
  rw [ratio_unique (u.mul v) (show ratio a v*(s*b)=s*a by rw [mul_left_comm,restore])]
  exact hit

theorem Can.step (edge : g.Feed q i d p) (ok : -1≤d ∧ d≤1) (eq : a=d*b+g.radix*r)
    (win : g.Can z p r b) : g.Can z (.read q i) a b := by
  intro c
  obtain ⟨t,link,label⟩ := install edge ok c
  exact Machine.encode link label eq (win t)

theorem Can.gate (eq : a=g.radix*r)
    (win : g.Can z (.read .after span) (-r) (b-g.radix^span*r)) :
    g.Can z (.gate .reflection) a b := by
  intro _
  exact Machine.issue (m := g.motor) eq (win reset)

theorem Can.done (g : Scale) (z : Nat) :
    g.Can z (.gate .stop) (g.radix^(g.addr z-1)) (g.echo (g.addr z)) :=
  fun _ => Machine.finish (z := g.target z) g.motor (fun _ => rfl)

end
end Planar.Shuttle.Scale
