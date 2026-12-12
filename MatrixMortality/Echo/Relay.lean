import MatrixMortality.Echo.Queue

/-!
# Binary fanout with a one-generation delay

Each parent sends two relays. They inherit the parent's phase and send
the first and second halves of its output. Their own phases do not matter.
The intermediate generation is even, preserving the next deletion phase.
-/

namespace MatrixMortality.Echo

variable {α : Type}

/-- A letter together with the low bit of its parent's ordinal. -/
abbrev Signal (α : Type) := α × Bool

/-- A signal can see its parent's phase but passes on its own. -/
def stamp (p : Beat α) : Beat (Signal α) :=
  fun x odd => (p x.1 x.2).map (·,odd)

/-- A letter of the old system, or one of its two relays. -/
abbrev Station (α : Type) := α ⊕ (α × Bool)

/-- Factor one generation into two. -/
def relay (p : Beat α) (h : ℕ) : Beat (Station α)
  | .inl a, _ => [.inr (a,false),.inr (a,true)]
  | .inr (a,side), odd =>
      (if side then (p a odd).drop h else (p a odd).take h).map Sum.inl

/-- The initial generation needs no information from its parents. -/
def seed (a : α) : Signal (Station α) := (.inl a,false)

namespace Relay

variable {p : Beat α} {h j k n : ℕ} {q : List α} {v : List (Signal (Station α))}

private def mid (l : ℕ) (a : α) : List (Signal (Station α)) :=
  [(.inr (a,false),offbeat l),(.inr (a,true),offbeat l)]

private theorem first (same : j%2=k%2) (code : v.map Prod.fst=q.map Sum.inl) :
    batch (direct (stamp (relay p h))) j v = batch mid k q ∧ v.length=q.length := by
  induction q generalizing v j k with
  | nil =>
    have empty : v=[] := List.map_eq_nil_iff.mp code
    simp [empty,batch]
  | cons a q ih =>
    cases v with
    | nil => simp at code
    | cons x v =>
      obtain ⟨head,tail⟩ := List.cons.inj code
      obtain ⟨next,size⟩ := ih (by omega : (j+1)%2=(k+1)%2) tail
      refine ⟨?_, by simp [size]⟩
      rw [batch,batch,next]
      have phase : offbeat j=offbeat k := by simp [offbeat,same]
      simp [mid,direct,stamp,relay,head,phase]

private theorem second (p : Beat α) (h j k : ℕ) (q : List α) :
    (batch (direct (stamp (relay p h))) j (batch mid k q)).map Prod.fst =
      (batch (direct p) k q).map Sum.inl ∧
      (batch mid k q).length=2*q.length := by
  induction q generalizing j k with
  | nil => simp [batch]
  | cons a q ih =>
    obtain ⟨next,size⟩ := ih (j+1+1) (k+1)
    refine ⟨?_, by simp [batch,mid,size]; omega⟩
    simp only [batch,mid,List.cons_append,List.nil_append,List.map_append,next]
    simp [direct,stamp,relay,List.map_map,Function.comp_def,← List.append_assoc]

private theorem forward (p : Beat α) (h : ℕ)
    (same : j%2=k%2) (code : v.map Prod.fst=q.map Sum.inl)
    (run : Drains (direct p) k q n) : Ends (direct (stamp (relay p h))) j v := by
  induction n using Nat.strong_induction_on generalizing k j v q with
  | h n ih =>
    by_cases empty : q=[]
    · have z : v=[] := by simpa [empty] using code
      subst v
      exact ⟨0,.nil _⟩
    obtain ⟨m,cost,next⟩ := Drains.round.mp run
    obtain ⟨one,sz⟩ := first (p := p) (h := h) same code
    obtain ⟨two,cz⟩ := second p h (j+v.length) k q
    rw [Ends.round,one,Ends.round]
    have pos := List.length_pos_of_ne_nil empty
    exact ih m (by omega) (by omega) two next

private theorem backward (p : Beat α) (h : ℕ)
    (same : j%2=k%2) (code : v.map Prod.fst=q.map Sum.inl)
    (run : Drains (direct (stamp (relay p h))) j v n) : Ends (direct p) k q := by
  induction n using Nat.strong_induction_on generalizing k j v q with
  | h n ih =>
    by_cases empty : q=[]
    · subst q
      exact ⟨0,.nil _⟩
    obtain ⟨one,sz⟩ := first (p := p) (h := h) same code
    obtain ⟨two,cz⟩ := second p h (j+v.length) k q
    obtain ⟨m,cost,next⟩ := Drains.round.mp run
    rw [one] at next
    obtain ⟨u,more,last⟩ := Drains.round.mp next
    have pos := List.length_pos_of_ne_nil empty
    exact Ends.round.mpr (ih u (by omega) (by omega) two last)

theorem exact_run (p : Beat α) (h : ℕ) (q : List α) :
    Ends (direct (stamp (relay p h))) 0 (q.map seed) ↔ Ends (direct p) 0 q := by
  have code : (q.map seed).map Prod.fst=List.map (Sum.inl : α → Station α) q := by
    simp [List.map_map,Function.comp_def,seed]
  exact ⟨fun ⟨_,run⟩ => backward p h rfl code run, fun ⟨_,run⟩ => forward p h rfl code run⟩

private theorem bound (pos : 2≤h) (size : ∀ a b, (p a b).length ≤ 2*h) :
    ∀ a b, (relay p h a b).length ≤ h := by
  rintro (a|⟨a,side⟩) b
  · exact pos
  · have := size a b
    cases side <;> simp [relay]
    omega

/-- Binary fanout, with a finite letterwise input encoding. -/
theorem binary [Finite α] (p : Beat α) :
    ∃ (β : Type) (_ : Finite β) (t : Beat β) (code : α → Signal β),
      (∀ a b, (t a b).length ≤ 2) ∧
      ∀ q, Ends (direct (stamp t)) 0 (q.map code) ↔ Ends (direct p) 0 q := by
  have finite := Set.finite_range (fun z : Signal α => (p z.1 z.2).length)
  obtain ⟨l,hl⟩ := finite.bddAbove
  have size : ∀ a b, (p a b).length ≤ l := fun a b => hl ⟨(a,b),rfl⟩
  clear finite hl
  induction l using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases small : n ≤ 4
    · have fit : ∀ a b, (p a b).length ≤ 2*2 := fun a b => (size a b).trans small
      exact ⟨_,inferInstance,relay p 2,seed,bound le_rfl fit,exact_run p 2⟩
    let h := n-1
    have fit : ∀ a b, (p a b).length ≤ 2*h := fun a b =>
      (size a b).trans (by unfold h; omega)
    have shorter := bound (by unfold h; omega : 2≤h) fit
    have shrink : ∀ a b, (stamp (relay p h) a b).length ≤ h := by
      intro a b
      simpa [stamp] using shorter a.1 a.2
    obtain ⟨β,fin,t,enc,lim,good⟩ := ih h (by unfold h; omega) (stamp (relay p h)) shrink
    refine ⟨β,fin,t,enc ∘ seed,lim,fun q => ?_⟩
    rw [← List.map_map,good,exact_run]

end Relay
end MatrixMortality.Echo
