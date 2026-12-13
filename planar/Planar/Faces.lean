import Planar.Fold

/-!
# From the gap language to a finite labelled graph

The two copies of each ordinary state let us forbid self-edges
without changing the language. Each gate has just one address.
-/

namespace Planar.Shuttle.Scale
open Prism
noncomputable section

/-- Digit plus a copy bit. -/
abbrev Color := Fin 3 × Bool

/-- The full finite set of addresses. -/
abbrev Vertex (g : Scale) := Gate ⊕ (Mode × Clock g × Color)

/-- Fold a position, keeping the incoming digit only on ordinary vertices. -/
def face (g : Scale) : Place → Color → Vertex g
  | .gate j,_ => .inl j
  | .read q n,c => .inr (q,g.dial n,c)

/-- The input test associated with this vertex. -/
def digit (g : Scale) : Vertex g → Int
  | .inl j => j.label
  | .inr (_,_,c) => c.1.val-1

theorem small (g : Scale) (i : Vertex g) : -1 ≤ g.digit i ∧ g.digit i ≤ 1 := by
  rcases i with j|⟨_,_,u,_⟩
  · cases j <;> simp [digit,Gate.label]
  · simp only [digit]; omega

/-- Directed edges of the checker. -/
def wire (g : Scale) (i j : Vertex g) :=
  i≠j ∧ ∃ q n c p t, i=g.face (.read q n) c ∧ j=g.face p t ∧ g.Feed q n (g.digit j) p

/-- The physical choice compiler. -/
def engine (g : Scale) : Graph (Vertex g) :=
  ⟨Classical.choice (ruler_exists _),g.wire,fun h => h.1,g.digit,g.small⟩

variable {g : Scale} {q : Mode} {n m : Nat} {c : Color} {p : Place} {d : Int} {i : Vertex g}

theorem no_edge {j : Gate} (edge : g.engine.edge (.inl j) i) : False := by
  obtain ⟨_,_,_,_,_,_,h,_⟩ := edge
  contradiction

private theorem Feed.adjust (step : g.Feed q n d p) (h : g.dial n=g.dial m) (c : Color) :
    ∃ p', g.face p c=g.face p' c ∧ g.Feed q m d p' := by
  rcases step with ⟨rfl,⟨ok,rfl⟩|⟨ask,rfl⟩|hit⟩|⟨nz,event⟩
  · exact ⟨.read q (m+1),by rw [face,face,sync h],.inl ⟨rfl,.inl ⟨ok,rfl⟩⟩⟩
  · exact ⟨_,rfl,.inl ⟨rfl,.inr (.inl ⟨(delay_eq _ h).mp ask,rfl⟩)⟩⟩
  · exact ⟨_,rfl,.inl ⟨rfl,.inr (.inr hit)⟩⟩
  · exact ⟨_,rfl,.inr ⟨nz,(signal_eq _ _ _ h).mp event⟩⟩

theorem extract (edge : g.engine.edge (g.face (.read q n) c) i) :
    ∃ p t, i=g.face p t ∧ g.Feed q n (g.engine.label i) p := by
  obtain ⟨_,q',n',c',p,t,eq,hit,step⟩ := edge
  simp only [face,Sum.inr.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,same,_⟩ := eq
  obtain ⟨w,line,ok⟩ := step.adjust same.symm t
  exact ⟨w,t,hit.trans line,ok⟩

theorem install (step : g.Feed q n d p) (ok : -1≤d ∧ d≤1) (c : Color) :
    ∃ t, g.engine.edge (g.face (.read q n) c) (g.face p t) ∧ d=g.engine.label (g.face p t) := by
  let t : Color := (⟨(d+1).toNat,by omega⟩,!c.2)
  have label : d=g.digit (g.face p t) := by
    cases p with
    | gate j => exact step.gate
    | read => simp only [digit,face,t]; omega
  have diff : g.face (.read q n) c≠g.face p t := by
    cases p with
    | gate => exact Sum.inr_ne_inl
    | read =>
      intro eq
      simp only [face,Sum.inr.injEq,Prod.mk.injEq] at eq
      have bad : c.2=(!c.2) := congrArg Prod.snd eq.2.2
      simp at bad
  exact ⟨t,⟨diff,q,n,c,p,t,rfl,rfl,label ▸ step⟩,label⟩

end
end Planar.Shuttle.Scale
