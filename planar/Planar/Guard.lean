import Planar.Pulse

/-! A complete prefix test, including possible termination. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The instructions which have not yet failed a digit check. -/
def enabled (ds : List Int) := Key.all.filter fun k => Window.fits ds k.code

theorem Reader.Hit.weaken {α : Type} {r : Reader α} {v : Vec2} {m n : Nat}
    (le : m ≤ n) (hit : r.Hit m v) : r.Hit n v := by
  obtain ⟨xs,ok,bound,eq⟩ := hit
  exact ⟨xs,ok,bound.trans le,eq⟩

namespace Test

variable (t : Test) {n : Nat} {v : Vec2}

theorem tile (a : Key) :
    t.reader.deck.tile a = Pipe.read a.code (a.action t.board) := rfl

theorem options {d : Int} {ds : List Int} (win : Window v (d::ds)) (hit : t.reader.Hit n v) :
    (Window.fits (d::ds) Key.stop = true ∧ SameLine v t.target) ∨
      ∃ a ∈ enabled (d::ds), ∃ m < n, t.reader.Hit m ((t.reader.deck.tile a).act v) := by
  rcases hit.peel win.head with eq | ⟨a, ha, m, lt, rest⟩
  · exact .inl ⟨win.compatible (t.visible.change eq), eq⟩
  · have nz := win.head.live.1
    have live := rest.live ((t.reader.deck.tile a).nz nz)
    rw [t.tile] at live
    exact .inr ⟨a, List.mem_filter.mpr ⟨(List.mem_filter.mp ha).1, win.permits nz live⟩,
      m, lt, rest⟩

theorem send {a : Key} {u : Vec2}
    (act : SameLine ((t.reader.deck.tile a).act v) u)
    (win : (t.run u).succeeds) : (t.run v).succeeds :=
  Reader.prepend (r := t.reader) (a := a) (by
    change a ∈ Key.all
    cases a with
    | issue op =>
      cases op with
      | slide e => cases e <;> decide
      | _ => decide
    | _ => decide) act win

theorem rotate {a : Key} (normal : a = .zero ∨ a = .one ∨ a = .two) :
    (t.reader.deck.tile a).act v = (Pipe.cut a.guard).act v := by
  rcases normal with rfl | rfl | rfl <;> rw [t.tile] <;>
    change ((Pipe.cut _).chain (Pipe.drain 0)).act v = _ <;>
    rw [Pipe.chain_act, Pipe.drain_zero]

end Test
end Planar.Sieve
