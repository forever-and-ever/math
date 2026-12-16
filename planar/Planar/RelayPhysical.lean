import Planar.RelayOrders

/-!
# Soundness for an arbitrary physical word

Passing through a legal control graph is not an assumption on the
word. The two exhausted covers provide its first observable event.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {a : Sites} {g : Scale} {target n k i : ℕ}
  {c : Clock} {d : ℤ} {v b : ℚ}

theorem Head.reflected (h : Head c k d v b 1600 3200) :
    Head c k (-d) (-v) (b-c.Z^k*v) 1600 4800 :=
  ⟨h.gap,neg_ne_zero.mpr h.nonzero,by rw [abs_neg]; exact h.small,
    low_neg h.front,low_less h.back (h.num.distant h.gap),h.num.neg,h.den.sub (h.num.shift k)⟩

theorem Head.turn (h : Head c k d v b 1600 3200) :
    ReturnHinge.flip (c.Z^k*v/b) = c.Z^k*(-v)/(b-c.Z^k*v) := by
  have u := low_ne h.back
  have w := low_ne h.reflected.back
  have nz : c.Z^k*v-b ≠ 0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp w))
  rw [ReturnHinge.flip]
  field_simp
  ring

namespace Layout

variable (p : Layout m g target a)
include p

theorem flash (valid : g.Accept target) : Flash g target m.clock (witness m a) := by
  intro n k d v b h seen
  obtain ⟨x,site,path⟩ := seen
  have loc : a (.band .reflection) x (m.clock.Z^k*(-v)/(b-m.clock.Z^k*v)) := by
    rw [← h.turn]
    exact site
  rcases p.resolve h.reflected loc path with view|⟨_,rfl,sign,zero⟩
  · simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add] using view.opening witness.weaken
  · have good : Eligible g k := .inr valid
    exact .inr ⟨good.ready,.inr (.inl ⟨good.tag,.inr ⟨sign,.inr
      ⟨rfl,by simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add] using zero⟩⟩⟩)⟩

theorem focus (valid : g.Accept target) : Focus g m.clock target (witness m a) := by
  refine ⟨witness.weaken,p.flash valid,?_⟩
  intro s n k d v b ne h seen
  obtain ⟨x,site,path⟩ := seen
  have loc : a s x (m.clock.Z^k*v/b) := by simpa only [orient_direct ne] using site
  have light : Head m.clock k d v b 1600 4800 :=
    {h.light with den := h.den.weaken (by decide)}
  exact (p.resolve light loc path).resolve_right (fun h => ne h.1)

theorem halts (eq : target = g.addr (g.input i)) (dead : m.dead) :
    Mortality.SourceMachine.U2Halts i := by
  subst target
  have ok := g.opened i
  have valid : g.Accept (g.addr (g.input i)) :=
    ⟨g.input i,rfl,stepSize_pos.trans ok.1,ok.2.1⟩
  obtain ⟨_,hit⟩ := p.start dead
  exact ((p.focus valid).lens valid).halts hit

end Layout
end Planar.Relay
