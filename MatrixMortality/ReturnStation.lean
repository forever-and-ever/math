import MatrixMortality.ReturnWall

/-!
# Isolated tests and optional activations

Each field has a hard zero in front of it. The value under test need
not be a bit, nor even nonnegative. In contrast, the optional run has
exactly one place where a write cannot increase the guard.
-/

namespace MatrixMortality.ReturnHinge

/-- The remaining part of the mask after the twenty increments and
the protected zero immediately following them. -/
structure Brush {q : ℚ} (g : Dial q) (s : Place q) (C : ℕ) (y : ℚ) : Prop where
  /-- Cap for a single increment. -/
  unit : 1 ≤ C
  /-- No negative digit before the next field. -/
  tail : Shelter s C 4 y
  /-- The guard itself is not incremented by a timely write. -/
  mask : g.mask = pack q (List.replicate 20 1 ++ [0]) y

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T D N C B n : ℕ}
  {d b : ℤ}

theorem Brush.guard (ink : Brush g s C y) (a : Reader g s T D N) :
    Guarded g s T D N C := by
  have f := a.glass.fit
  have rest := ink.tail.prepend (d := 0) (by decide) (by simp) f
  exact ⟨a,coat_of_prefix f ink.unit rest (by rw [ink.mask,pack_append]; rfl),ink.unit⟩

theorem Walk.field (w : Walk g s n (pack q [0,d,1] x)) (a : Guarded g s T D N C)
    (cap : d.natAbs ≤ B) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+2*C) ≤ D) : (d = 0 ∨ d = 1) ∧ Shorter g s n x := by
  have first : Step g s n 0 (pack q [d,1] x) := by
    obtain ⟨e,_,el,eh,u,rfl⟩ := back.split
    obtain ⟨i,y,il,ih,t,rfl⟩ := u.split
    have f := a.reader.glass.fit
    have safe : Safe 0 [d,1,e,i] := ⟨by omega,by omega,by omega,by omega,trivial⟩
    rcases w.scan a.reader (by simp) cap one eh ih (t.lower f (Nat.zero_le _))
      (by omega) safe (by omega) with step|⟨bad,_⟩
    · exact step
    · contradiction
  rcases first with ⟨_,t⟩|⟨_,t⟩
  · obtain ⟨_,test,rest⟩ := t.walk.wall (ds := [d]) (v := 1) a (by simp) le_rfl one
      (by simpa using cap) (by simp) back (by simp; omega)
    exact ⟨test _ (by simp),rest⟩
  · obtain ⟨_,next,eq⟩ := a.coat.lift (ds := [d,1]) (by simp) back
    have unit := a.unit
    have lim : ∀ e ∈ [d+1], e.natAbs ≤ B+C := by
      intro e h
      have same : e = d+1 := by simpa using h
      omega
    have last := ((eq ▸ t.walk : Walk g s n _).wall (ds := [d+1]) (v := 2)
      a (by simp) (by decide) (by omega) lim (by simp) next (by simp; omega)).1
    contradiction

/-- The two copies of a comparison together enforce exact equality. -/
theorem tracks_agree {e : ℤ} (first : -e = 0 ∨ -e = 1)
    (second : 1-e = 0 ∨ 1-e = 1) : e = 0 := by omega

theorem Walk.pair (w : Walk g s n (pack q [0,d,b,1] x)) (a : Guarded g s T D N C)
    (bits : Binary [d,b]) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+3*C) ≤ D) : Shorter g s n x := by
  have ok : Binary [0,d,b] := List.forall_mem_cons.mpr ⟨.inl rfl,bits⟩
  have lim := ok.small one
  exact (w.wall (ds := [0,d,b]) (v := 1) a (by simp) le_rfl one
    (fun e h => (lim e h).2) (fun e h => (lim e (List.mem_of_mem_tail h)).1) back room).2.2

/-- A decision followed by twenty more zeros and the right guard. -/
def socket : List ℤ := 0 :: (List.replicate 20 0 ++ [1])

private theorem activated (ink : Brush g s C y) (x : ℚ) :
    pack q (List.replicate 20 0 ++ [1]) x + g.mask =
      pack q (List.replicate 20 1 ++ [1]) (x+y) := by
  have eq := pack_lift q (List.replicate 20 0) (pack q [1] x) (pack q [0] y)
  rw [ink.mask,pack_append,pack_append,pack_append]
  have tail : pack q [1] x+pack q [0] y = pack q [1] (x+y) := by simp [pack]; ring
  simpa only [List.length_replicate,List.map_replicate,zero_add,tail] using eq

theorem Walk.socket (w : Walk g s n (pack q socket x)) (a : Reader g s T D N)
    (ink : Brush g s C y) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+21*C) ≤ D) : Shorter g s n x ∨ Shorter g s n (x+y) := by
  have bits : Binary (List.replicate 20 0 ++ [1]) := by simp [Binary]
  have seen := back.stripe a.glass.fit (bits.small one)
  rcases w.step a (d := 0) (by simp) seen (by omega) with ⟨_,t⟩|⟨_,t⟩
  · exact .inl (t.walk.wall (ds := List.replicate 20 0) (v := 1) (ink.guard a)
      (by decide) le_rfl one (by simp)
      (by simp) back (by rw [List.length_replicate]; omega)).2.2
  · have path : Walk g s n (pack q (List.replicate 20 1 ++ [1]) (x+y)) := by
      rw [← activated ink]
      exact t.walk
    have lim : (1:ℤ).natAbs ≤ B+C := by omega
    exact .inr (path.wall (ds := List.replicate 20 1) (v := 1) (ink.guard a)
      (by decide) le_rfl lim (by simp; omega)
      (by simp) (back.add ink.tail) (by rw [List.length_replicate]; omega)).2.2

theorem Brush.activate (ink : Brush g s C y) (f : g.Fit s)
    (path : Live g s (g.data (x+y))) : Live g s (g.data (pack q socket x)) := by
  have bits : Binary (List.replicate 20 1 ++ [1]) := by simp [Binary]
  have run := (activated ink x).symm ▸ bits.live f path
  rw [socket,pack,Int.cast_zero]
  exact run.write f

end MatrixMortality.ReturnHinge
