import MatrixMortality.ReturnStation

/-!
# The compulsory write at a frame boundary

Before the marker writes, the first field may be an arbitrary signed
sum. If a word gets past it without the compulsory write, the following
zero and negative force a late write, raising the guard at place twenty.
-/

namespace MatrixMortality.ReturnHinge

/-- The unfilled pattern after a marker, with first field d. -/
def hollow (d : ℤ) := d :: 0 :: (List.replicate 18 (-1) ++ [1])

/-- The pattern after its first twenty places have been incremented. -/
def filled (d : ℤ) := d :: 1 :: (List.replicate 18 0 ++ [1])

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T D N C B n : ℕ}
  {d v : ℤ} {ds : List ℤ}

theorem Brush.fill (ink : Brush g s C y) (d : ℤ) (x : ℚ) :
    pack q (hollow d) x + g.mask = pack q (filled (d+1)) (x+y) := by
  have line := pack_lift q (d::0::List.replicate 18 (-1)) (pack q [1] x) (pack q [0] y)
  have tail : pack q [1] x+pack q [0] y = pack q [1] (x+y) := by simp [pack]; ring
  rw [ink.mask]
  simpa only [hollow,filled,List.cons_append,Nat.reduceAdd,List.length_cons,List.length_replicate,
    List.map_cons,List.map_replicate,zero_add,neg_add_cancel,tail,← pack_append] using line

private theorem unpaid (back : Shelter s B 4 x) (f : g.Fit s) (one : 1 ≤ B) (k : ℕ) :
    Shelter s B 0 (pack q (List.replicate k (-1) ++ [1]) x) := by
  induction k with
  | zero => exact (back.lower f (Nat.zero_le _)).digit (d := 1) f one
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,pack]
    exact ih.digit f (by simpa using one)

private theorem raised (w : Walk g s n (pack q (ds++[1]) x + g.mask))
    (a : Guarded g s T D N C) (short : ds.length ≤ 19)
    (bits : Binary (ds.map (·+1))) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+20*C) ≤ D) : False := by
  obtain ⟨y,next,eq⟩ := a.coat.lift (ds := ds++[1]) (by simp; omega) back
  have path : Walk g s n (pack q (ds.map (·+1)++[2]) y) := by
    rw [show ds.map (·+1)++[2] = (ds++[1]).map (·+1) by simp,← eq]
    exact w
  have lim := bits.small (show 1 ≤ B+C by omega)
  have unit := a.unit
  have pay := Nat.mul_le_mul_right C short
  have hit := (path.wall (ds := ds.map (·+1)) (v := 2) a (by simp; omega)
    (by decide) (by omega) (fun e h => (lim e h).2)
    (fun e h => (lim e (List.mem_of_mem_tail h)).1) next
    (by rw [List.length_map]; omega)).1
  contradiction

private theorem negative (w : Walk g s n (pack q (List.replicate 18 (-1) ++ [1]) x))
    (a : Guarded g s T D N C) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*B ≤ D) : False := by
  have neg : (-1:ℤ).natAbs ≤ B := by simpa using one
  have trial := w.scan (d := -1) (b := -1) (c := -1) (e := -1) (i := -1) a.reader
    neg neg neg neg neg (unpaid back a.reader.glass.fit one 13) room
    (by norm_num [Safe]) (by decide)
  rcases trial with (⟨bit,_⟩|⟨zero,_⟩)|⟨gate,_⟩ <;> omega

private theorem forced (w : Walk g s n (pack q (0::(List.replicate 18 (-1) ++ [1])) x))
    (a : Guarded g s T D N C) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+20*C) ≤ D) : False := by
  have tail := unpaid back a.reader.glass.fit one
  have neg : (-1:ℤ).natAbs ≤ B := by simpa using one
  have h := w.scan (d := 0) (b := -1) (c := -1) (e := -1) (i := -1) a.reader
    (by simp) neg neg neg neg (tail 14) (by omega) (by norm_num [Safe]) (by decide)
  rcases h with (⟨_,t⟩|⟨_,t⟩)|⟨bad,_⟩
  · exact negative t.walk a one back (by omega)
  · exact raised (ds := List.replicate 18 (-1)) t.walk a (by decide)
      (by simp [Binary]) one back room
  · contradiction

theorem Walk.no_omission (w : Walk g s n (pack q (hollow d) x))
    (a : Guarded g s T D N C) (cap : d.natAbs ≤ B) (one : 1 ≤ B)
    (back : Shelter s B 4 x) (room : 2*(B+20*C) ≤ D) : False := by
  have neg : (-1:ℤ).natAbs ≤ B := by simpa using one
  have ok : Safe d [0,-1,-1,-1] := ⟨by omega,by omega,by omega,by omega,trivial⟩
  have h := w.scan (d := d) (b := 0) (c := -1) (e := -1) (i := -1) a.reader
    cap (by simp) neg neg neg (unpaid back a.reader.glass.fit one 15) (by omega) ok (by omega)
  rcases h with (⟨_,t⟩|⟨_,t⟩)|⟨_,bad,_⟩
  · exact forced t.walk a one back room
  · exact raised (ds := 0::List.replicate 18 (-1)) t.walk a (by decide)
      (by simp [Binary]) one back room
  · omega

theorem Walk.filled (w : Walk g s n (pack q (filled d) x)) (a : Guarded g s T D N C)
    (cap : d.natAbs ≤ B) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+20*C) ≤ D) : (d = 0 ∨ d = 1) ∧ Shorter g s n x := by
  obtain ⟨_,test,t⟩ := w.wall (ds := d::1::List.replicate 18 0) (v := 1) a
    (by simp) le_rfl one (by simp [cap,one]) (by simp) back room
  exact ⟨test _ (List.mem_cons_self ..),t⟩

/-- A zero marker must write. A one marker must take a gate. -/
theorem Walk.boundary (w : Walk g s n (pack q (v::hollow d) x))
    (a : Reader g s T D N) (ink : Brush g s C y) (bit : v = 0 ∨ v = 1)
    (cap : d.natAbs ≤ B) (one : 1 ≤ B) (back : Shelter s B 4 x)
    (room : 2*(B+21*C) ≤ D) :
    (v = 0 ∧ (d+1 = 0 ∨ d+1 = 1) ∧ Shorter g s n (x+y)) ∨
    (v = 1 ∧ Seal g s n (pack q (hollow d) x)) := by
  have neg : (-1:ℤ).natAbs ≤ B := by simpa using one
  have ok : Safe v [d,0,-1,-1] := ⟨by omega,by omega,by omega,by omega,trivial⟩
  have h := w.scan (d := v) (b := d) (c := 0) (e := -1) (i := -1) a
    (by omega) cap (by simp) neg neg (unpaid back a.glass.fit one 16) (by omega) ok (by omega)
  rcases h with (⟨_,t⟩|⟨zero,t⟩)|⟨gate,_,out⟩
  · exact (Walk.no_omission (d := d) t.walk (ink.guard a) cap one back (by omega)).elim
  · have path : Walk g s n (pack q (ReturnHinge.filled (d+1)) (x+y)) := by
      rw [← ink.fill]
      exact t.walk
    have unit := ink.unit
    exact .inl ⟨zero,path.filled (ink.guard a) (by omega) (by omega) (back.add ink.tail)
      (by omega)⟩
  · exact .inr ⟨gate,out⟩

end MatrixMortality.ReturnHinge
