import MatrixMortality.ReturnWalk

/-!
# Forcing a protected run of digits

A guard is a one seen before a write can run out of ink. Even if the
first field has arbitrary sign, its attempted repair cannot lower the
guard. The argument charges one copy of the mask per remaining place.
-/

namespace MatrixMortality.ReturnHinge

/-- Parsers whose mask begins with twenty ones and a nonnegative fringe. -/
structure Guarded {q : ℚ} (g : Dial q) (s : Place q) (T D N C : ℕ) : Prop where
  /-- The unrestricted five-digit parser. -/
  reader : Reader g s T D N
  /-- The longest compulsory local increment. -/
  coat : Coat g s C
  /-- Room for a unit increment. -/
  unit : 1 ≤ C

/-- Binary fields, in increasing order of powers. -/
def Binary (ds : List ℤ) := ∀ d ∈ ds, d = 0 ∨ d = 1

variable {q x : ℚ} {s : Place q} {g : Dial q} {T D N C B n : ℕ}
  {d v : ℤ} {ds : List ℤ}

theorem Binary.tail (h : Binary (d::ds)) : Binary ds :=
  fun e he => h e (List.mem_cons_of_mem _ he)

theorem Binary.small (h : Binary ds) (one : 1 ≤ B) :
    ∀ e ∈ ds, 0 ≤ e ∧ e.natAbs ≤ B := by
  intro e he
  have bit := h _ he
  omega

theorem Binary.live (h : Binary ds) (f : g.Fit s) (back : Live g s (g.data x)) :
    Live g s (g.data (pack q ds x)) := by
  induction ds with
  | nil => exact back
  | cons d ds ih => exact (ih h.tail).plain f (h _ (List.mem_cons_self ..))

theorem Walk.wall (w : Walk g s n (pack q (ds++[v]) x)) (a : Guarded g s T D N C)
    (short : ds.length ≤ 20) (guard : 1 ≤ v) (cap : v.natAbs ≤ B)
    (fields : ∀ e ∈ ds, e.natAbs ≤ B) (rest : ∀ e ∈ ds.tail, 0 ≤ e)
    (back : Shelter s B 4 x) (room : 2*(B+ds.length*C) ≤ D) :
    v = 1 ∧ Binary ds ∧ Shorter g s n x := by
  have f := a.reader.glass.fit
  have unit := a.unit
  induction len : ds.length generalizing ds v x B with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    have le : 2*B ≤ D := by simpa using room
    rcases w.step a.reader cap back le with ⟨bit,t⟩|⟨zero,_⟩
    · exact ⟨by omega,by simp [Binary],t⟩
    · omega
  | succ k ih =>
    cases ds with
    | nil => simp at len
    | cons d ds =>
      have bounds := List.forall_mem_cons.mp fields
      have tail : ∀ e ∈ ds, 0 ≤ e := rest
      have near := back.prepend (show 0 ≤ v by omega) cap f
      have look := near.stripe (ds := ds) f (fun e he => ⟨tail e he,bounds.2 e he⟩)
      have line := pack_append q ds [v] x
      have seen : Shelter s B 4 (pack q (ds++[v]) x) := line.symm ▸ look
      have less : 2*(B+ds.length*C+C) ≤ D := by
        simpa only [List.length_cons,Nat.succ_mul,← Nat.add_assoc] using room
      have reach : ds.length+1 ≤ 20 := short
      have length : ds.length = k := Nat.succ.inj len
      rcases w.step a.reader bounds.1 seen (by omega) with ⟨bit,t⟩|⟨_,t⟩
      · have low : ∀ e ∈ ds.tail, 0 ≤ e := fun e he => tail e (List.mem_of_mem_tail he)
        obtain ⟨last,bits,path⟩ := ih t.walk (by omega) guard cap bounds.2 low back
          (by omega) length
        exact ⟨last,List.forall_mem_cons.mpr ⟨bit,bits⟩,path⟩
      · obtain ⟨y,next,eq⟩ := a.coat.lift (ds := ds++[v])
          (by simpa using reach) back
        have path : Walk g s n (pack q (ds.map (·+1)++[v+1]) y) := by
          rw [show ds.map (·+1)++[v+1] = (ds++[v]).map (·+1) by simp,← eq]
          exact t.walk
        have range : ∀ e ∈ ds.map (·+1), e.natAbs ≤ B+C ∧ 0 ≤ e := by
          intro e he
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
          have lim := bounds.2 i hi
          have pos := tail i hi
          omega
        have last := (ih path (by simp; omega) (by omega) (by omega)
          (fun e he => (range e he).1) (fun e he => (range e (List.mem_of_mem_tail he)).2)
          next (by rw [List.length_map]; omega) (by rw [List.length_map,length])).1
        omega

end MatrixMortality.ReturnHinge
