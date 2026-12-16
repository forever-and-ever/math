import MatrixMortality.ReturnBoundary

/-!
# A certificate for a region of protected positions

The data are exact rational numbers in the digit chart. A split must
certify both futures. A failed private field may prune a branch only
by the two explicit bit alternatives. The certificate makes no
reference to the success of a word, its length or its spelling.
-/

namespace MatrixMortality.ReturnHinge

/-- A common account for all local guard proofs. -/
structure Account {q : ℚ} (g : Dial q) (s : Place q) (B : ℕ) (y : ℚ) : Prop where
  /-- A unit digit fits in the uniform allowance. -/
  one : 1 ≤ B
  /-- Allow for overlapping copies of the mask at a bad read. -/
  costs : ∃ T D N C, Reader g s T D N ∧ Brush g s C y ∧ 2*(B+21*C) ≤ D

/-- All possibilities up to a pause or gate. With the flag set, a pause
cannot occur until at least one physical instruction has been consumed. -/
inductive Cover {q : ℚ} (g : Dial q) (s : Place q) (B : ℕ) (y : ℚ)
    (pause gate : ℚ → Prop) : Bool → ℚ → Prop where
  | stop {x : ℚ} (here : pause x) : Cover g s B y pause gate false x
  | ones {x : ℚ} {k : ℕ} {strict : Bool} (back : Fringe s B x)
      (tail : Cover g s B y pause gate false x) :
      Cover g s B y pause gate strict (pack q (List.replicate (k+1) 1) x)
  | field {x : ℚ} {d : ℤ} {strict : Bool} (cap : d.natAbs ≤ B)
      (back : Shelter s B 4 x)
      (tail : d = 0 ∨ d = 1 → Cover g s B y pause gate false x) :
      Cover g s B y pause gate strict (pack q [0,d,1] x)
  | pair {x : ℚ} {d b : ℤ} {strict : Bool} (bits : Binary [d,b])
      (back : Shelter s B 4 x) (tail : Cover g s B y pause gate false x) :
      Cover g s B y pause gate strict (pack q [0,d,b,1] x)
  | choose {x : ℚ} {strict : Bool} (back : Shelter s B 4 x)
      (dark : Cover g s B y pause gate false x)
      (fire : Cover g s B y pause gate false (x+y)) :
      Cover g s B y pause gate strict (pack q socket x)
  | start {x : ℚ} {d : ℤ} {strict : Bool} (cap : d.natAbs ≤ B)
      (back : Shelter s B 4 x)
      (tail : d = 0 ∨ d = 1 → Cover g s B y pause gate false x) :
      Cover g s B y pause gate strict (pack q (filled d) x)
  | frame {x : ℚ} {d : ℤ} {strict : Bool} (cap : d.natAbs ≤ B)
      (back : Shelter s B 4 x)
      (tail : d+1 = 0 ∨ d+1 = 1 → Cover g s B y pause gate false (x+y)) :
      Cover g s B y pause gate strict (pack q (0::hollow d) x)
  | endAt {x z : ℚ} {d : ℤ} {strict : Bool} (cap : d.natAbs ≤ B)
      (back : Shelter s B 4 x)
      (balance : pack q (hollow d) x+g.mask = g.base-g.gain*(g.device.delta+z))
      (here : gate z) :
      Cover g s B y pause gate strict (pack q (1::hollow d) x)

variable {q x y z : ℚ} {s : Place q} {g : Dial q} {B n m : ℕ}
  {strict : Bool} {pause gate : ℚ → Prop}

theorem Exit.weaken (e : Exit g s m z) (le : m ≤ n) : Exit g s n z := by
  rcases e with stop|⟨low,k,less,path⟩
  · exact .inl stop
  · exact .inr ⟨low,k,less.trans_le le,path⟩

private def Result (g : Dial q) (s : Place q) (pause gate : ℚ → Prop)
    (strict : Bool) (n : ℕ) :=
  (∃ x, pause x ∧ ∃ k ≤ n, (strict = true → k < n) ∧ Walk g s k x) ∨
    ∃ z, gate z ∧ Exit g s n z

private theorem result_of_short (a : Shorter g s n x)
    (ih : ∀ {m}, Walk g s m x → Result g s pause gate false m) :
    Result g s pause gate strict n := by
  obtain ⟨m,lt,w⟩ := a
  rcases ih w with ⟨v,h,k,le,_,t⟩|⟨v,h,e⟩
  · exact .inl ⟨v,h,k,le.trans lt.le,fun _ => le.trans_lt lt,t⟩
  · exact .inr ⟨v,h,e.weaken lt.le⟩

private theorem Cover.sound (c : Cover g s B y pause gate strict x) (a : Account g s B y)
    (w : Walk g s n x) : Result g s pause gate strict n := by
  obtain ⟨one,T,D,N,C,r,ink,pay⟩ := a
  have guards := ink.guard r
  induction c generalizing n with
  | stop here => exact .inl ⟨_,here,n,le_rfl,by simp,w⟩
  | @ones x k _ back _ ih =>
    have look := back.ones r.glass.fit one k
    rcases w.fringe (d := 1) r one look (by omega) with ⟨_,t⟩|⟨zero,_⟩
    · obtain ⟨m,lt,path⟩ := t
      exact result_of_short ⟨m,lt,path.ones r back one (by omega)⟩ ih
    · contradiction
  | field cap back _ ih =>
    obtain ⟨test,t⟩ := w.field guards cap one back (by omega)
    exact result_of_short t (ih test)
  | pair bits back _ ih => exact result_of_short (w.pair guards bits one back (by omega)) ih
  | choose back _ _ dark fire =>
    rcases w.socket r ink one back pay with t|t
    · exact result_of_short t dark
    · exact result_of_short t fire
  | start cap back _ ih =>
    obtain ⟨test,t⟩ := w.filled guards cap one back (by omega)
    exact result_of_short t (ih test)
  | frame cap back _ ih =>
    rcases w.boundary r ink (.inl rfl) cap one back pay with ⟨_,bit,t⟩|⟨bad,_⟩
    · exact result_of_short t (ih bit)
    · contradiction
  | endAt cap back line here =>
    rcases w.boundary r ink (.inr rfl) cap one back pay with ⟨bad,_⟩|⟨_,out⟩
    · contradiction
    · exact .inr ⟨_,here,out.exact r.glass.fit line⟩

/-- The physical witness cannot bypass the prescribed pauses and gates. -/
theorem Cover.follow (c : Cover g s B y pause gate true x) (a : Account g s B y)
    (w : Walk g s n x) :
    (∃ z, pause z ∧ Shorter g s n z) ∨ ∃ z, gate z ∧ Exit g s n z := by
  rcases c.sound a w with ⟨v,h,k,_,less,next⟩|out
  · exact .inl ⟨v,h,k,less rfl,next⟩
  · exact .inr out

end MatrixMortality.ReturnHinge
