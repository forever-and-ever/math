import Planar.RelayEscutcheon

/-!
# Cutting the exact account of a segment
-/

namespace Planar.Relay
open Shuttle (Scale)
open Shuttle.Scale (beat)
open Prism (Bit)
open MatrixMortality.HeptagonalRelay (Packet)
open MatrixMortality ReturnHinge

noncomputable section
open Classical

variable {g : Scale} {target : ℕ}

open Beam

namespace Gird

variable (k : Gird) (m : Rig) (x : Canvas)

/-- Absolute amount consumed between two cuts. Settled digits
give the first term, and every write is reimbursed in full. -/
def net (z : ℤ) (d : ℕ) := k.price m x z d - k.fees m x z d*m.dial.mask

theorem exchange (z : ℤ) (d : ℕ) (b : Beam) (u : ℚ) :
    m.r^(k.cut z) * (Window.roll m (k.row x z d) b).eval u =
      k.net m x z d + m.r^(k.cut (z+d))*b.eval u := by
  have eq := Window.display_eq (k.row x z d) m b u
  rw [Tile.extend,← Rig.r] at eq
  rw [← k.length x z d,zpow_add₀ m.r_ne,zpow_natCast,net,price,fees]
  linear_combination m.r^(k.cut z) * eq

theorem net_add (z : ℤ) (d n : ℕ) :
    k.net m x z (d+n) = k.net m x z d + k.net m x (z+d) n := by
  have b := fixed 0
  have together := k.exchange m x z (d+n) b 0
  have right := k.exchange m x (z+d) n b 0
  have left := k.exchange m x z d (Window.roll m (k.row x (z+d) n) b) 0
  rw [append,Window.roll_append,Nat.cast_add,← add_assoc] at together
  linear_combination left + right - together

end Gird

/-- Equation for a position before the cell numbered l. The
parameter u carries the entire as-yet-unverified data. -/
def AtCut (m : Rig) (c : Angles g target) (p : Plan g target) (l : ℕ)
    (data y : Beam) :=
  ∀ u, c.layout.net m (c.design p) 0 l + m.r^(c.layout.cut l)*y.eval u =
    input m.dial (data.eval u)

namespace AtCut

variable {m : Rig} {c : Angles g target} {p q : Plan g target} {l d : ℕ}
  {data y b : Beam}

theorem initial (m : Rig) (c : Angles g target) (p : Plan g target) (data : Beam) :
    AtCut m c p 0 data ((source m).apply data) := by
  intro u
  simp [Gird.net,Gird.price,Gird.fees,Gird.nil,Window.display,Window.writes,pack,
    Beam.apply_eval,source_eval,c.cut_zero]

theorem unique (a : AtCut m c p l data y) (b' : AtCut m c p l data b) : y = b := by
  refine ext_eval fun u => ?_
  exact mul_left_cancel₀ (zpow_ne_zero _ m.r_ne)
    (add_left_cancel ((a u).trans (b' u).symm))

theorem apply (a : AtCut m c p l data y) (z : Beam) :
    AtCut m c p l (data.apply z) (y.apply z) := by
  intro u
  rw [apply_eval,apply_eval]
  exact a _

theorem step (a : AtCut m c p l data y)
    (prior : c.layout.row (c.design p) 0 l = c.layout.row (c.design q) 0 l)
    (push : Window.roll m (c.layout.row (c.design q) l d) b = y) :
    AtCut m c q (l+d) data b := by
  have base : c.layout.net m (c.design p) 0 l = c.layout.net m (c.design q) 0 l := by
    rw [Gird.net,Gird.net,Gird.price,Gird.price,Gird.fees,Gird.fees,prior]
  intro u
  have shift := a u
  rw [base,← push,Gird.exchange] at shift
  rw [Gird.net_add,Nat.cast_add,zero_add,add_assoc]
  exact shift

theorem measured (a : AtCut m c p l data y) (x : Canvas) :
    Window.roll m (c.layout.row x l d) b = y ↔
      ∀ u, c.layout.net m (c.design p) 0 l +
        (c.layout.net m x l d + m.r^(c.layout.cut (l+d:ℕ))*b.eval u) =
          input m.dial (data.eval u) := by
  have equivalence (u : ℚ) :
      c.layout.net m (c.design p) 0 l +
        (c.layout.net m x l d + m.r^(c.layout.cut (l+d:ℕ))*b.eval u) =
          input m.dial (data.eval u) ↔
      (Window.roll m (c.layout.row x l d) b).eval u = y.eval u := by
    rw [Nat.cast_add,← Gird.exchange,← a u,add_right_inj,
      mul_right_inj' (zpow_ne_zero _ m.r_ne)]
  exact ⟨fun h u => (equivalence u).mpr (by rw [h]),
    fun h => ext_eval fun u => (equivalence u).mp (h u)⟩

end AtCut

end

end Planar.Relay
