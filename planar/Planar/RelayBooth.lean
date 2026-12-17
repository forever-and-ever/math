import Planar.RelayFuse

/-!
# A panel for a whole frame or either part of it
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

namespace Angles

variable {c : Angles g target} {p : Plan g target} {n l d : ℕ} {m : Rig}
  {e : ℤ → ℤ} {x : Grid g target} {start : Beam}

/-- Nonempty interval inside one frame, with no gate marker inside. -/
structure Section (c : Angles g target) (p : Plan g target) (n l d : ℕ) : Prop where
  first : c.baseAt n ≤ l
  last : l+(d+1) ≤ c.baseAt (n+1)
  before : n < p.extent

/-- What an arbitrary switch setting does to the supplied beam. -/
def reading (m : Rig) (c : Angles g target) (p : Plan g target) (e : ℤ → ℤ)
    (l d : ℕ) (start : Beam) (x : Grid g target) (endAt : Beam) :=
  Window.roll m (c.layout.row (c.draft p x e) l (d+1)) endAt = start

/-- Keep the five-digit shield at the right. -/
def booth (m : Rig) (c : Angles g target) (p : Plan g target) (e : ℤ → ℤ)
    (n l d : ℕ) (start : Beam) (w : List Window) (y : Beam) :=
  ∃ x t, c.Propose p n l (l+(d+1)) x ∧ Paid m t ∧ reading m c p e l d start x t ∧
    w = c.layout.strip (c.draft p x e) l d ∧ y = fringe m t

theorem Section.switches (sectioned : c.Section p n l d)
    (prop : c.Propose p n l (l+(d+1)) x)
    {k : ℕ} {b : Bool} {t h : List Window}
    (here : h ++ switch k b :: t = c.layout.strip (c.draft p x e) l d)
    (f : Bool) :
    ∃ y s, c.Propose p n l (l+(d+1)) y ∧
      h ++ switch k f :: s = c.layout.strip (c.draft p y e) l d := by
  obtain ⟨le,_,tip⟩ := c.layout.switch_info _ here.symm
  have atButton := c.layout.tip_flip _ tip
  obtain ⟨y,ok,fire,past⟩ := c.choose prop sectioned.first sectioned.last f
    (by omega) (by omega) atButton
  have bit : (c.draft p y e (l+h.length)).press = f := by
    cases f <;> simp [draft,fire,lamp]
  obtain ⟨s,eq⟩ := c.layout.altered _ here.symm
    (fun j _ lt => c.draft_past p e past lt)
  rw [bit] at eq
  exact ⟨y,s,ok,eq.symm⟩

theorem Section.bounds (sectioned : c.Section p n l d)
    (high : 180*beat ≤ target) (space : Room m) (budget : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius)
    (small : c.ErrorAt e)
    (prop : c.Propose p n l (l+(d+1)) x) {t : Beam} (paid : Paid m t) :
    Window.Bounded m (c.layout.strip (c.draft p x e) l d) (fringe m t) := by
  refine Window.bounded_fringe space paid ?_ ?_
  · rw [c.layout.strip_all _ (Atom.Sized m)]
    intro w h
    obtain ⟨z,_,hi,rfl⟩ := (c.layout.mem _).mp h
    have limit := sectioned.last
    exact c.draft_sized space budget high prop.safe prop.past small (by omega)
  · refine c.layout.strip_rest _ Atom.Interior ?_
    intro z lo _
    exact Tile.inner _ _ (mt (c.layout_head z).mp (by omega))

theorem Section.panel (sectioned : c.Section p n l d)
    (high : 180*beat ≤ target) (space : Room m) (budget : 4*(202+2*Fintype.card (Jet g target)) ≤ m.radius)
    (small : c.ErrorAt e) {leave gate : Beam → Prop}
    (pay : ∀ x, c.Propose p n l (l+(d+1)) x →
       ∃ t, Paid m t ∧ reading m c p e l d start x t)
    (advance : ∀ x t, c.Propose p n l (l+(d+1)) x → reading m c p e l d start x t →
      Window.Pass (c.layout.row (c.draft p x e) l (d+1)) →
      Panel m leave gate false (fringe m t)) :
    Panel m leave gate true start := by
  have showAll : Exhibition m leave gate start (d+1) (booth m c p e n l d start) := by
    refine ⟨space,?_,?_,?_,?_,?_⟩
    · rintro _ _ ⟨x,_,_,_,_,rfl,_⟩
      exact c.layout.strip_count ..
    · rintro _ _ ⟨x,_,prop,paid,_,rfl,rfl⟩
      exact sectioned.bounds high space budget small prop paid
    · rintro _ _ ⟨x,_,_,_,eq,rfl,rfl⟩
      rw [c.layout.strip_full]
      exact eq
    · rintro h k b t _ ⟨x,_,prop,_,_,here,_⟩ f
      obtain ⟨y,s,new,eq⟩ := sectioned.switches prop here f
      obtain ⟨z,paid,price⟩ := pay y new
      exact ⟨s,fringe m z,y,z,new,paid,price,eq,rfl⟩
    · rintro _ _ ⟨x,_,prop,_,price,rfl,rfl⟩ pass
      exact advance _ _ prop price ((c.layout.strip_all _ Atom.Pass).mp pass)
  have initial := c.propose p n l (l+(d+1))
  obtain ⟨y,paid,eq⟩ := pay _ initial
  refine showAll.panel (l := c.layout.strip (c.draft p p.grid e) l d) (x := fringe m y)
    ⟨_,_,initial,paid,eq,rfl,rfl⟩ ?_
  exact List.ne_nil_of_length_pos (by rw [Gird.strip_count]; omega)

end Angles

end

end Planar.Relay
