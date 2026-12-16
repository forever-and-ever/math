import MatrixMortality.ReturnShelter

/-!
# Keeping a physical budget across a protected region

The prefix allowance is needed at launch and immediately after a
reflection. Ordinary continuations need no such allowance. A halt and
a reflection are distinguished by the exact quotient after the write.
-/

namespace MatrixMortality.ReturnHinge

/-- A successful read with at most n letters left. -/
def Walk {q : ℚ} (g : Dial q) (s : Place q) (n : ℕ) (x : ℚ) :=
  ∃ k ≤ n, ∃ m ≤ 6, g.Trail s k (g.v^m*g.data x)

/-- A strictly shorter continuation. -/
def Shorter {q : ℚ} (g : Dial q) (s : Place q) (n : ℕ) (x : ℚ) :=
  ∃ k < n, Walk g s k x

/-- Exact alternatives at a marker, in the pulse coordinate. -/
def Exit {q : ℚ} (g : Dial q) (s : Place q) (n : ℕ) (z : ℚ) :=
  z = 1-g.edge ∨ (Reads s 1 z 0 ∧ ∃ k < n,
    g.Trail s k (g.v^6*g.data (g.base-g.gain*flip z)))

/-- A gate at a marker, in the digit coordinate just before its write. -/
def Seal {q : ℚ} (g : Dial q) (s : Place q) (n : ℕ) (x : ℚ) :=
  ∃ z, x+g.mask = g.base-g.gain*(g.device.delta+z) ∧ Exit g s n z

/-- The two ordinary instructions. -/
def Step {q : ℚ} (g : Dial q) (s : Place q) (n : ℕ) (d : ℤ) (x : ℚ) :=
  ((d = 0 ∨ d = 1) ∧ Shorter g s n x) ∨ (d = 0 ∧ Shorter g s n (x+g.mask))

variable {q x y z : ℚ} {s : Place q} {g : Dial q} {m n k T D N B : ℕ}
  {d b c e i : ℤ}

theorem Walk.plain (tail : g.Trail s k (g.data x)) : Walk g s k x :=
  ⟨k,le_rfl,0,by decide,by simpa using tail⟩

theorem Walk.weaken (w : Walk g s k x) (le : k ≤ n) : Walk g s n x := by
  obtain ⟨l,h,a⟩ := w
  exact ⟨l,h.trans le,a⟩

theorem Shorter.walk (w : Shorter g s n x) : Walk g s n x := by
  obtain ⟨k,h,t⟩ := w
  exact t.weaken h.le

theorem Shorter.weaken (w : Shorter g s k x) (le : k ≤ n) : Shorter g s n x := by
  obtain ⟨l,h,t⟩ := w
  exact ⟨l,h.trans_le le,t⟩

theorem Exit.gate (a : Exit g s n z) (f : g.Fit s) :
    ∃ k, g.Gate s k (g.device.delta+z) := by
  rcases a with rfl|⟨low,k,_,t⟩
  · rw [show g.device.delta+(1-g.edge) = 1-1/g.edge by
      change g.edge-1/g.edge+(1-g.edge) = _
      ring]
    exact ⟨_,.stop⟩
  · have nz : 1-z ≠ 0 := ((Reads.one.sub low).alter (by ring : (1:ℚ)-0=1)).unit.1
    have eq : g.t+g.d*(1-1/(1-z)) = g.v^6*g.data (g.base-g.gain*flip z) := by
      rw [f.point,← flip_eq nz,sub_sub_cancel]
    rw [show g.device.delta+z = 1+(g.device.delta-(1-z)) by ring]
    exact ⟨_,.reflect nz (eq.symm ▸ t)⟩

theorem Seal.exact (h : Seal g s n x) (f : g.Fit s)
    (line : x+g.mask = g.base-g.gain*(g.device.delta+z)) : Exit g s n z := by
  obtain ⟨v,eq,t⟩ := h
  have nz : g.gain ≠ 0 := by linarith [f.gain.1]
  have same := add_left_cancel (mul_left_cancel₀ nz (sub_right_injective (eq.symm.trans line)))
  exact same ▸ t

theorem Seal.negative (h : Seal g s n (b+q^7*x)) (a : Glass g s T D)
    (cap : b.natAbs ≤ D) (mem : x ∈ s.ring) : b < 0 := by
  obtain ⟨z,line,out⟩ := h
  obtain ⟨_,gate⟩ := out.gate a.fit
  obtain ⟨_,_,sig⟩ := gate.face a.fit
  have rule := sig.high
  have digit := a.digit sig cap mem line
  omega

theorem Walk.read (w : Walk g s n (d+q^7*x)) (a : Reader g s T D N)
    (size : Bounded s D [d,b,c,e,i] y)
    (tail : x = pack q [b,c,e,i] y) (safe : Safe d [b,c,e,i])
    (quiet : d=1 → b= -2 → c=0) : Step g s n d x ∨ d = 1 ∧ Seal g s n x := by
  obtain ⟨l,le,_,small,path⟩ := w
  subst x
  obtain ⟨k,lt,r⟩ := a.parse size rfl safe quiet small (by rw [pack]; exact path)
  have cut := lt.trans_le le
  cases r with
  | plain bit t => exact .inl (.inl ⟨bit,k,cut,.plain t⟩)
  | write zero t => exact .inl (.inr ⟨zero,k,cut,.plain t⟩)
  | reflect one low line t => exact .inr ⟨one,_,line,.inr ⟨low,k,cut,t⟩⟩
  | finish one line => exact .inr ⟨one,1-g.edge,by rw [line,add_sub_assoc],.inl rfl⟩

/-- A gate requires a one immediately before a negative digit. -/
theorem Walk.scan (w : Walk g s n (pack q [d,b,c,e,i] y)) (a : Reader g s T D N)
    (front : d.natAbs ≤ B) (bh : b.natAbs ≤ B) (ch : c.natAbs ≤ B)
    (eh : e.natAbs ≤ B) (ih : i.natAbs ≤ B) (t : Shelter s B 0 y) (room : 2*B ≤ D)
    (safe : Safe d [b,c,e,i]) (quiet : d=1 → b= -2 → c=0) :
    Step g s n d (pack q [b,c,e,i] y) ∨
      d = 1 ∧ b < 0 ∧ Seal g s n (pack q [b,c,e,i] y) := by
  have lim := t.size a.glass.fit
  have size : Bounded s D [d,b,c,e,i] y := by
    refine ⟨?_,t.integral,lim.trans (by exact_mod_cast room)⟩
    have le : B ≤ D := by omega
    simp [front.trans le,bh.trans le,ch.trans le,eh.trans le,ih.trans le]
  rcases w.read a size rfl safe quiet with step|⟨one,out⟩
  · exact .inl step
  · exact .inr ⟨one,out.negative a.glass (by omega) size.tail.tail.pack,out⟩

/-- A fringe with signed internal digits. Only its first digit must be
nonnegative in order to protect a preceding one. -/
def Fringe {q : ℚ} (s : Place q) (B : ℕ) (x : ℚ) :=
  ∃ (b c e i : ℤ) (y : ℚ), 0 ≤ b ∧ b.natAbs ≤ B ∧ c.natAbs ≤ B ∧
    e.natAbs ≤ B ∧ i.natAbs ≤ B ∧ Safe b [c,e,i] ∧ Shelter s B 0 y ∧
    x = pack q [b,c,e,i] y

theorem Shelter.fringe (tail : Shelter s B 4 x) : Fringe s B x := by
  obtain ⟨b,_,bl,bh,bTail,rfl⟩ := tail.split
  obtain ⟨c,_,cl,ch,cTail,rfl⟩ := bTail.split
  obtain ⟨e,_,el,eh,eTail,rfl⟩ := cTail.split
  obtain ⟨i,y,il,ih,t,rfl⟩ := eTail.split
  exact ⟨b,c,e,i,y,bl,bh,ch,eh,ih,⟨fun _ => by omega,fun _ => by omega,
    fun _ => by omega,trivial⟩,t,rfl⟩

theorem Shelter.digit (tail : Shelter s B 0 y) (f : g.Fit s) (cap : d.natAbs ≤ B) :
    Shelter s B 0 (d+q^7*y) :=
  .rest (s.ring.add_mem (s.cast _) (s.ring.mul_mem (s.ring.pow_mem s.small 7) tail.integral))
    (f.digit_bound cap (tail.size f))

theorem Fringe.one (tail : Fringe s B x) (f : g.Fit s) (one : 1 ≤ B) :
    Fringe s B (1+q^7*x) := by
  obtain ⟨b,c,e,i,y,_,bh,ch,eh,ih,safe,t,rfl⟩ := tail
  exact ⟨1,b,c,e,_,by decide,one,bh,ch,eh,
    ⟨by omega,safe.1,safe.2.1,trivial⟩,t.digit f ih,by simp [pack]⟩

theorem Walk.fringe (w : Walk g s n (d+q^7*x)) (a : Reader g s T D N)
    (front : d.natAbs ≤ B) (tail : Fringe s B x) (room : 2*B ≤ D) :
    Step g s n d x := by
  obtain ⟨b,c,e,i,y,bl,bh,ch,eh,ih,ok,t,rfl⟩ := tail
  have safe : Safe d [b,c,e,i] := ⟨by omega,ok⟩
  rcases w.scan a front bh ch eh ih t room safe (by omega) with step|⟨_,neg,_⟩
  · exact step
  · exact (bl.not_gt neg).elim

theorem Walk.step (w : Walk g s n (d+q^7*x)) (a : Reader g s T D N)
    (front : d.natAbs ≤ B) (tail : Shelter s B 4 x) (room : 2*B ≤ D) :
    Step g s n d x :=
  w.fringe a front tail.fringe room

theorem Fringe.ones (h : Fringe s B x) (f : g.Fit s) (one : 1 ≤ B) (k : ℕ) :
    Fringe s B (pack q (List.replicate k 1) x) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [List.replicate_succ,pack,Int.cast_one]
    exact ih.one f one

/-- Traverse an arbitrary run of ones preceding a field or a marker. -/
theorem Walk.ones (w : Walk g s n (pack q (List.replicate k 1) x))
    (a : Reader g s T D N) (back : Fringe s B x)
    (one : 1 ≤ B) (room : 2*B ≤ D) : Walk g s n x := by
  induction k with
  | zero => exact w
  | succ k ih =>
    have seen := back.ones a.glass.fit one k
    rcases w.fringe a (d := 1) one seen room with ⟨_,t⟩|⟨zero,_⟩
    · exact ih t.walk
    · contradiction

end MatrixMortality.ReturnHinge
