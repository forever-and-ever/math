import MatrixMortality.ReturnDispatch

/-!
# Parsing a first instruction from an unrestricted path

No regular language, synchronization or bound on the remaining path
is assumed. Each continuation is an actual strictly shorter path.
-/

namespace MatrixMortality.ReturnHinge

/-- The involution of the arithmetic reader. -/
def flip (x : ℚ) := x/(x-1)

/-- Semantics of a single read. The natural index is the number of
physical letters still needed in the indicated continuation. -/
inductive Read {q : ℚ} (g : Dial q) (s : Place q) (d : ℤ) (x : ℚ) : ℕ → Prop where
  | plain {k : ℕ} (bit : d = 0 ∨ d = 1) (tail : g.Trail s k (g.data x)) : Read g s d x k
  | write {k : ℕ} (zero : d = 0) (tail : g.Trail s k (g.data (x+g.mask))) : Read g s d x k
  | reflect {k : ℕ} {z : ℚ} (one : d = 1) (low : Reads s 1 z 0)
      (line : x+g.mask = g.base-g.gain*(g.device.delta+z))
      (tail : g.Trail s k (g.v^6*g.data (g.base-g.gain*flip z))) : Read g s d x k
  | finish (one : d = 1) (line : x+g.mask = g.base-g.gain*(g.device.delta+1-g.edge)) :
      Read g s d x 0

variable {q x y z : ℚ} {s : Place q} {g : Dial q} {T D N m n : ℕ}
  {d b c h j : ℤ} {ds : List ℤ}

theorem flip_eq (nz : x ≠ 0) : flip (1-x) = 1-1/x := by
  rw [flip,show 1-x-1= -x by ring]
  field_simp
  ring

theorem Dial.Fit.tail_value (f : g.Fit s) (sig : Dial.Face s z h j) :
    g.data (g.base-g.gain*z) ∈ s.ring := by
  have ctr := s.ring.add_mem f.localT.integral (s.ring.mul_mem f.localD.integral sig.integral)
  have inv := (f.localV.inv (by decide) (by norm_num) (by norm_num)).integral
  have eq : g.data (g.base-g.gain*z) = (g.v⁻¹)^6*(g.t+g.d*z) := by
    rw [f.point,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ f.vneg.ne)]
  exact eq.symm ▸ s.ring.mul_mem (s.ring.pow_mem inv 6) ctr

namespace Reader

private theorem simple (a : Reader g s T D N) (bit : d=0 ∨ d=1)
    (mem : x ∈ s.ring) (ok : ReturnSpelling.ordinary ds = true) (tail : g.Trail s m y)
    (expr : g.data (d+q^7*x) = spell g ds y) : Read g s d x m := by
  have f := a.glass.fit
  have zero := a.glass.zero.film.integral
  have suffix := (tail.inside f.window).2.integral
  rcases ordinary_cases ok with rfl|rfl|rfl
  · have line : g.data (d+q^7*x) = pre g (0:ℤ) 0 y := by
      rw [Int.cast_zero]; exact expr.trans (f.plain_zero y)
    obtain ⟨_,rfl⟩ := f.match_bit zero bit (by decide) mem suffix s.ring.zero_mem line
    exact .plain bit (by rwa [add_zero] at tail)
  · have line : g.data (d+q^7*x) = pre g (1:ℤ) 0 y := by
      rw [Int.cast_one]; exact expr.trans (f.plain_one y)
    obtain ⟨_,rfl⟩ := f.match_bit zero bit (by decide) mem suffix s.ring.zero_mem line
    exact .plain bit (by rwa [add_zero] at tail)
  · have line : g.data (d+q^7*x) = pre g (0:ℤ) g.mask y := by
      rw [Int.cast_zero]; exact expr.trans (f.write_zero y)
    obtain ⟨zeroBit,rfl⟩ := f.match_bit zero bit (by decide) mem suffix f.maskAt line
    exact .write zeroBit tail

private theorem cross (a : Reader g s T D N) (one : d=1)
    (gate : g.Gate s m z) (sig : Dial.Face s z h j)
    (line : x+g.mask = g.base-g.gain*z) (even : h ≠ 1) (miss : h ≠ 2) :
    ∃ k ≤ m, Read g s d x k := by
  have f := a.glass.fit
  rcases sig.high with rfl|rfl|rfl|rfl
  · obtain ⟨k,u,rfl,nz,rfl,t⟩ := a.glass.reflects gate sig
    have low := sig.leading.sub (f.tuned.offset.lower (by decide))
    have near : Reads s 1 (1-u) 0 := by
      rw [show 1+(g.device.delta-u)-g.device.delta=1-u by ring] at low
      exact low.alter (by norm_num)
    refine ⟨k,by omega,.reflect one near ?_ ?_⟩
    · rw [line]; ring
    · rwa [flip_eq nz,← f.point]
  · contradiction
  · contradiction
  · obtain ⟨rfl,rfl⟩ := a.glass.endpoint gate sig
    have eq : g.device.delta+1-g.edge=1-1/g.edge := by
      change g.edge-1/g.edge+1-g.edge=_
      ring
    exact ⟨0,le_rfl,.finish one (by rwa [eq])⟩

/-- Exact parsing, including the initial six toggles and the toggles
left behind by each reflection. -/
theorem parse (a : Reader g s T D N)
    (size : Bounded s D (d::b::c::ds) x) (len : ds.length=2)
    (safe : Safe d (b::c::ds)) (quiet : d=1 → b= -2 → c=0)
    (start : m ≤ 6) (path : g.Trail s n (g.v^m*g.data (pack q (d::b::c::ds) x))) :
    ∃ k < n, Read g s d (pack q (b::c::ds) x) k := by
  obtain ⟨bit,verdict⟩ := a.census.census size (by simp [len]) safe start path
  have full := a.dispatch (by simp [len]) size verdict
  rcases full with ⟨w,ok,y,eq,k,budget,tail⟩|⟨r,budget,z,gate,eq,h,j,sig⟩
  · rw [pack] at eq
    exact ⟨k,by omega,a.simple bit size.tail.pack ok tail eq⟩
  · have f := a.glass.fit
    have expr : g.data (d+q^7*pack q (b::c::ds) x) =
        pre g (1:ℤ) g.mask (g.data (g.base-g.gain*z)) := by
      rw [Int.cast_one]; exact eq
    obtain ⟨one,same⟩ := f.match_bit a.glass.zero.film.integral bit (by decide)
      size.tail.pack (f.tail_value sig) f.maskAt expr
    have law := (f.data_eq same).symm
    have line := law
    rw [pack] at line
    have high := a.glass.digit sig (size.digits b (by simp)) size.tail.tail.pack line
    have miss : h ≠ 2 := by
      rintro rfl
      have test := quiet one (by omega)
      subst c
      have second : b = -2 := by omega
      subst b
      rw [pack,Int.cast_zero,zero_add,← mul_assoc,← pow_add] at line
      exact a.glass.no_middle gate sig size.tail.tail.tail.pack (by norm_num at line; exact line)
    obtain ⟨k,le,t⟩ := a.cross one gate sig law (by omega) miss
    exact ⟨k,by omega,t⟩

end Reader
end MatrixMortality.ReturnHinge
