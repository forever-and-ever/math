import MatrixMortality.ReturnMeter

/-!
# From circuit remainders to the unrestricted parser

The program may be arbitrarily long. It supplies one uniform budget T
for its four quotients, not bounds on later words. The mask reserves
five zeros after its twenty ones for the right guard and its fringe.
-/

namespace MatrixMortality.ReturnHinge

/-- Real separation is set independently of the residue characteristic. -/
structure Quiet (q : ℚ) (T : ℕ) : Prop where
  /-- The reset slope is positive after dividing by the toggle. -/
  sign : q < 0
  /-- The charge includes the explicit places of the mask. -/
  fund : |q| * (T+24) ≤ 1/1000

/-- Low places of the mask, common to every program. -/
def apron := List.replicate 20 (1:ℤ) ++ List.replicate 5 0

/-- Sufficient bounds on four remainders. -/
structure Program {q : ℚ} (g : Dial q) (s : Place q) (T : ℕ) : Prop where
  /-- The uninspected part of the mask. -/
  mask : ∃ y, Meter s T y ∧ g.mask = pack q apron y
  /-- Background begins with a zero and a one. -/
  base : Deferred s T 2 (g.base-q^7)
  /-- Two separated tracks. -/
  gain : Deferred s T 2 (g.gain-1)
  /-- The negative pole parameter. -/
  edge : Deferred s T 2 (g.edge-(-1))

variable {q x y : ℚ} {s : Place q} {g : Dial q} {T B D : ℕ}

theorem Quiet.size (h : Quiet q T) : |q| ≤ 1/1000 := by
  have pos := mul_nonneg (abs_nonneg q) (Nat.cast_nonneg T (α := ℚ))
  linarith only [h.fund,pos,abs_nonneg q]

theorem Quiet.small (h : Quiet q T) : |q| ≤ 1 := h.size.trans (by norm_num)

theorem Quiet.pay (h : Quiet q T) : |q| * T ≤ 1/1000 := by
  linarith only [h.fund,abs_nonneg q]

theorem Quiet.apron (h : Quiet q T) (tail : Meter s T y) :
    Deferred s (T+24) 1 (pack q ReturnHinge.apron y-1) := by
  have bound (k : ℕ) (d : ℤ) (hd : d = 0 ∨ d = 1) {B : ℚ} {x : ℚ} (m : Meter s B x) :
      Meter s (B+k) (pack q (List.replicate k d) x) := by
    have v : Meter s 1 d := by
      rcases hd with rfl|rfl
      · exact ⟨by simp,by simp⟩
      · exact ⟨by simp,by simp⟩
    induction k with
    | zero => simpa [pack] using m
    | succ k ih =>
      rw [List.replicate_succ,pack]
      exact (v.add (ih.damp (Meter.scale h.small 7))).relax (by push_cast; linarith)
  have rest := bound 19 1 (.inr rfl) (bound 5 0 (.inl rfl) tail)
  refine ⟨_,rest.relax (by norm_num; linarith),?_⟩
  rw [ReturnHinge.apron,pack_append,show (20:ℕ) = 19+1 from rfl,List.replicate_succ,pack]
  simp

theorem pack_zero (q : ℚ) (k : ℕ) (x : ℚ) :
    pack q (List.replicate k 0) x = (q^7)^k*x := by
  induction k with
  | zero => simp [pack]
  | succ k ih => rw [List.replicate_succ,pack,ih,pow_succ' (q^7) k,mul_assoc,Int.cast_zero,zero_add]

theorem pack_one (q : ℚ) (k : ℕ) (x : ℚ) :
    (1-q^7)*pack q (List.replicate k 1) x = 1+(q^7)^k*((1-q^7)*x-1) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [List.replicate_succ,pack,Int.cast_one,pow_succ']
    linear_combination q^7*ih

theorem Program.tape (p : Program g s T) (h : Quiet q T) : Tape g s (2*T+1) := by
  obtain ⟨y,mem,line⟩ := p.mask
  have v := mem.damp ((Meter.scale h.small 7).power 5)
  have m := ((Meter.one.sub (Meter.scale h.small 7)).mul v).sub Meter.one
  have bound := m.damp (Meter.scale h.small 111)
  refine ⟨_,bound.mem,bound.size.trans (by push_cast; linarith),?_⟩
  rw [line,apron,pack_append,pack_one,pack_zero]
  ring

theorem Program.brush (p : Program g s T) : ∃ y, Brush g s (T+1) y := by
  obtain ⟨y,mem,line⟩ := p.mask
  have zeros (k : ℕ) : Shelter s (T+1) k (pack q (List.replicate k 0) y) := by
    induction k with
    | zero => exact mem.shelter.relax (Nat.le_succ _)
    | succ k ih => exact .next (d := 0) le_rfl (by simp) ih
  exact ⟨_,Nat.succ_pos _,zeros 4,by rw [line,apron,pack_append,pack_append]; rfl⟩

theorem Program.slopes (p : Program g s T) : Slopes g s (2*T+1) := by
  have lift {x a : ℚ} (d : Deferred s T 2 (x-a)) :
      ∃ y ∈ s.ring, |y| ≤ ((2*T+1:ℕ):ℚ) ∧ x = a+q^14*y := by
    obtain ⟨_,v,eq⟩ := d
    exact ⟨_,v.mem,v.size.trans (by push_cast; linarith [(abs_nonneg _).trans v.size]),
      by rw [show q^14 = (q^7)^2 by ring,← eq]; ring⟩
  exact ⟨lift p.base,lift p.gain,lift p.edge⟩

theorem Program.fit (p : Program g s T) (h : Quiet q T) : g.Fit s ∧ 1/2 ≤ g.mask := by
  obtain ⟨y,my,line⟩ := p.mask
  have tight {x : ℚ} (v : Deferred s T 2 x) : |x| ≤ 1/1000 :=
    (v.cost h.small (by decide)).trans h.pay
  have mask := h.apron my
  have range : 1/2 ≤ g.mask ∧ g.mask ≤ 2 := by
    rw [line]
    constructor <;> linarith only [abs_le.mp ((mask.cost h.small le_rfl).trans h.fund)]
  have first := (Deferred.power s h.small (show 1 ≤ 1 by decide))
  have digit : Deferred s 1 1 (q^7) := by simpa using first
  have small : |q^7| ≤ 1/1000 := (digit.cost h.small le_rfl).trans (by simpa using h.size)
  have base : Reads s 7 g.base 0 := by
    have v := p.base.error (s.ring.pow_mem s.small 7)
    exact v.coarsen (by decide) (Reads.tail 7)
  refine ⟨⟨h.sign,h.size,⟨by linarith [range.1],range.2⟩,?_,?_,?_,?_,
    base.lower (by decide),(p.gain.error s.ring.one_mem).lower (by decide),
    (p.edge.error (by simp)).lower (by decide)⟩,range.1⟩
  · exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp (tight p.base),abs_le.mp small])
  · constructor <;> linarith only [abs_le.mp (tight p.gain)]
  · simpa only [sub_neg_eq_add] using tight p.edge
  · rw [line,← sub_add_cancel (pack q apron y) 1]
    exact s.ring.add_mem (mask.total h.small).mem s.ring.one_mem

/-- Denominator scale, fixed before choosing the prime. -/
def separation (T D : ℕ) :=
  4*allowance (2*T+1) D + 1000*(T+24)

theorem quiet_radix {M R : ℕ} (size : separation T D ≤ R) (pos : 0 < M) :
    Quiet (radix R M) T := by
  have real : 1000*(T+24) ≤ R :=
    (Nat.le_add_left _ (4*allowance (2*T+1) D)).trans size
  obtain ⟨sign,_,hi⟩ := radix_bounds (show 0 < R by omega) pos
  have cost : (1000:ℚ)*(T+24) ≤ R := by exact_mod_cast real
  refine ⟨sign,(mul_le_mul_of_nonneg_right hi (by positivity : (0:ℚ) ≤ T+24)).trans ?_⟩
  have large : (0:ℚ) < R := by linarith [Nat.cast_nonneg (α := ℚ) T]
  field_simp
  linarith

theorem Program.compile {R M : ℕ} {s : Place (radix R M)} {g : Dial (radix R M)}
    (p : Program g s T) (size : separation T D ≤ R) (pos : 0 < M)
    (clear : Clear s (4*(reserve R + allowance (2*T+1) D + 10))) :
    Reader g s (2*T+1) D (reserve R) ∧ ∃ y, Brush g s (T+1) y := by
  have h := quiet_radix size pos
  obtain ⟨f,half⟩ := p.fit h
  have room : 4*allowance (2*T+1) D + 1000 ≤ R :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right 1000 (Nat.succ_pos (T+23))) _).trans size
  exact ⟨(affordable _ _).radix_reader room pos f (p.tape h) p.slopes half clear,p.brush⟩

end MatrixMortality.ReturnHinge
