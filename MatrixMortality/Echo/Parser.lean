import MatrixMortality.Echo.Noise

/-!
# Reading an unrestricted product

The remaining suffix of a word need not have any special form. Its
effect starts beyond the queue, so the next cell must still be read
correctly. A short final word cannot hide a mark by shifting the clock.
-/

namespace MatrixMortality.Echo.Beacon

open Scale RationalBlock

variable (p : Beacon)

/-- Excess waits contributed by one blank period. -/
def stride := (2*p.period-1)*p.periodSize

theorem stride_pos : 0<p.stride :=
  Nat.mul_pos (by have := p.pos; omega) p.period_pos

/-- The denominator clears the stride as well as separating signed digits. -/
def scale : Scale :=
  ⟨(8*(p.b:ℤ)+1)*p.stride, mul_pos (by omega) (by exact_mod_cast p.stride_pos)⟩

theorem room : 8*(p.b:ℤ)<p.scale.q := by
  have high : (1:ℤ)≤p.stride := by exact_mod_cast p.stride_pos
  exact lt_of_lt_of_le (by omega : 8*(p.b:ℤ)<8*p.b+1)
    (le_mul_of_one_le_right (by positivity) high)

/-- The scalar equation with an arbitrary trailing wait u. -/
def Match (s : Scale) (j : ℕ) (q : List Bool) (ks : List ℕ) (u : ℕ) : Prop :=
  value s.r (ks++[u]) =
    p.readout s j + p.marks s.r q - s.r^ks.length*p.readout s 0 +
      s.r^(p.b*q.length)*p.noise s j ks u

variable {p} {j u : ℕ} {q : List Bool} {ks : List ℕ}

private theorem Match.read (hit : p.Match p.scale j q ks u)
    {i : ℕ} (early : i<p.b*q.length) :
    ((ks++[u]).getD i 0 : ℤ) =
      p.program (j*p.b+i) + (p.data p.scale q).digit i -
        (if i<ks.length then 0 else (p.program (i-ks.length) : ℤ)) := by
  obtain ⟨tail,val,bound⟩ := p.noise_small p.scale j ks u
  have good : ((p.drum p.scale j).add (p.data p.scale q)).Bound (2*p.b) := by
    rw [two_mul]
    exact (p.drum_small _ _).add (p.data_small _ _)
  have eq := Stream.observe _ _ _ _ p.room good (p.drum_small p.scale 0)
    bound (ks++[u]) ks.length (p.b*q.length) (by
      simp only [Stream.add,data_value,val]
      exact hit) early
  simpa only [Stream.add,drum,periodic,Stream.delay,zero_mul,zero_add] using eq

theorem Match.force {x : Bool} (hit : p.Match p.scale j (x::q) ks u)
    (long : p.b≤ks.length) : ∃ tail, ks=p.clock j x++tail := by
  refine ⟨ks.drop p.b,?_⟩
  have front : ks.take p.b=p.clock j x := by
    apply List.ext_getElem
    · rw [List.length_take,clock_length,min_eq_left long]
    · intro i _ lt
      rw [clock_length] at lt
      have early : i<p.b*(x::q).length := by rw [List.length_cons,Nat.mul_succ]; omega
      have small : i<ks.length := lt.trans_le long
      have same := hit.read early
      rw [if_pos small,sub_zero,List.getD_append _ _ _ _ small,data_head _ _ _ _ lt] at same
      rw [List.getElem_take]
      have raw : ks.getD i 0 = (p.clock j x).getD i 0 := by
        rw [digit p j x lt]
        exact_mod_cast same
      rwa [List.getD_eq_getElem _ _ small,List.getD_eq_getElem _ _ (by rwa [clock_length])]
        at raw
  rw [← front,List.take_append_drop]

private theorem marker (hit : p.Match p.scale j q ks u)
    (space : 3*p.period≤q.length) (short : ks.length<p.b) :
    ks.length=0 ∧ j%p.period=0 := by
  let i := ks.length+p.period*p.b
  have pos := p.b_pos
  have cells := p.pos
  have large := p.wide
  have span : p.b≤p.period*p.b := Nat.le_mul_of_pos_left _ cells
  have before : ks.length < i := by unfold i; omega
  have early : i<p.b*q.length := by
    have cap := Nat.mul_le_mul_right p.b space
    rw [mul_comm p.b]
    unfold i
    rw [mul_assoc] at cap
    omega
  have read := hit.read early
  have frame := (p.limits (i-ks.length)).2.mpr (by unfold i; simp)
  rw [List.getD_eq_default _ _ (by simp; omega), if_neg (by omega),frame] at read
  have loc : p.program (j*p.b+i)=2 := by
    rcases p.data_range p.scale q i with z|z <;> omega
  have aligns := (p.limits _).2.mp loc
  have sub : p.b ∣ ks.length := by
    have total := dvd_trans (dvd_mul_left p.b p.period) aligns
    have rem := (Nat.dvd_add_right (dvd_mul_left p.b j)).mp total
    exact (Nat.dvd_add_left (dvd_mul_left p.b p.period)).mp rem
  have size := Nat.eq_zero_of_dvd_of_lt sub short
  have rr : p.period*p.b ∣ j*p.b := by
    exact (Nat.dvd_add_left (show p.period*p.b ∣ i by simp [i,size])).mp aligns
  exact ⟨size,Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_right pos rr)⟩

theorem Match.stop (hit : p.Match p.scale j q ks u)
    (space : 3*p.period≤q.length) (short : ks.length<p.b) : p.nodes j q=[] := by
  obtain ⟨n,align⟩ := marker hit space short
  rw [blank_iff]
  refine p.all_blank p.scale q ?_
  intro i pos before
  have same := hit.read before
  rw [List.getD_eq_default _ _ (by simp [n]; omega), if_neg (by omega),n,Nat.sub_zero] at same
  have rotate (k : ℕ) : p.program (k*p.period*p.b+i) = p.program i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,add_mul,add_right_comm,cycle,ih]
  obtain ⟨k,eq⟩ := Nat.dvd_of_mod_eq_zero align
  rw [eq,mul_comm p.period k,rotate] at same
  omega

end MatrixMortality.Echo.Beacon
