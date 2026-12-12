import MatrixMortality.Echo.Parser

/-!
# Exact simulation of a periodic table

An entire b-commit block reads one cell. In the reverse direction the
digit theorem forces exactly that block unless the whole tape is blank.
-/

namespace MatrixMortality.Echo.Beacon

open RationalBlock

variable (p : Beacon) (s : Scale) (j : ℕ)

private theorem clock_gain (x : Bool) :
    gain s.r (p.clock j x) = -s.r^(p.b*(p.output j x).length) := by
  have even : p.b*(p.output j x).length%2=0 := by
    rw [Nat.mul_mod,output_even]; simp
  rw [gain,clock_length,clock_sum,neg_pow_of_odd 1 p.b_odd,
    neg_pow_of_even _ even,one_pow,neg_one_mul]

private theorem transport (x : Bool) (ks : List ℕ) (u : ℕ) :
    p.noise s j (p.clock j x++ks) u =
      p.marks s.r (p.output j x) + s.r^(p.b*(p.output j x).length)*p.noise s (j+1) ks u := by
  rw [noise,noise,pulse_append,gain_append,clock_gain,pow_succ]
  linear_combination p.clock_pulse s.r j x (s.ne_one p.b_pos)

/-- Removing one exact block preserves the remaining scalar query. -/
theorem tick (x : Bool) (q : List Bool) (ks : List ℕ) (u : ℕ) :
    p.Match s j (x::q) (p.clock j x++ks) u ↔
      p.Match s (j+1) (q++p.output j x) ks u := by
  rw [Match,Match,List.append_assoc,value_append,value_clock,clock_length,
    List.length_append,clock_length,List.length_cons,List.length_append,
    show x::q=[x]++q from rfl,marks_append,marks_append,List.length_singleton,
    p.drum_rotate s j,transport]
  simp only [Nat.mul_add,Nat.mul_one,pow_add]
  have positive : 0<s.r := lt_trans zero_lt_one s.big
  have nz : s.r^p.b≠0 := (pow_pos positive _).ne'
  constructor
  · intro h
    apply mul_left_cancel₀ nz
    linear_combination h
  · intro h
    linear_combination s.r^p.b*h

variable {p j} {x : Bool} {q : List Bool} {ks : List ℕ} {u : ℕ}

theorem Match.reflect (hit : p.Match p.scale j q ks u) (room : 3*p.period≤q.length) :
    p.Extinct j q := by
  induction ks using (measure List.length).wf.induction generalizing j q with
  | h ks ih =>
    rcases lt_or_ge ks.length p.b with short|large
    · exact .blank (hit.stop room short)
    cases q with
    | nil => exact .blank rfl
    | cons x q =>
      obtain ⟨tail,rfl⟩ := hit.force large
      have next := (p.tick _ _ _ _ _ _).mp hit
      have cost : tail.length < (p.clock j x++tail).length := by
        rw [List.length_append,clock_length]
        have := p.b_pos
        omega
      refine .tick (ih tail cost next ?_)
      have := p.pos
      rw [List.length_append,output_size]
      rw [List.length_cons] at room
      omega

private theorem can_stop (p : Beacon) (j n : ℕ) (sync : j%p.period=0) :
    p.Match p.scale j (List.replicate n false) [] 0 := by
  have even : j%2=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero p.even)
      (Nat.dvd_of_mod_eq_zero sync))
  simp only [Match,noise,drum_reset _ _ sync,phase,even,neg_pow_of_even 1 even,
    gain,pulse,value,List.nil_append,List.sum_nil,List.length_nil,pow_zero,marks_blank]
  push_cast
  ring

/-- The commits finish on a period boundary; the output uses whole pairs of cells. -/
def Aligned (p : Beacon) (j : ℕ) (ks : List ℕ) : Prop :=
  p.periodSize ∣ j*p.b+ks.length ∧ 2*p.b ∣ ks.sum

theorem Aligned.tick {tail : List ℕ} (h : p.Aligned (j+1) tail) (bit : Bool) :
    p.Aligned j (p.clock j bit ++ tail) := by
  rw [Aligned,List.length_append,List.sum_append,clock_length,clock_sum]
  have pairs := Nat.dvd_of_mod_eq_zero (p.output_even j bit)
  rw [← add_assoc,← Nat.succ_mul]
  exact ⟨h.1,dvd_add (by rw [mul_comm p.b]; exact mul_dvd_mul_right pairs _) h.2⟩

private theorem can_wait (p : Beacon) (t j n : ℕ) (pos : 0<n) (sync : (j+t)%p.period=0) :
    ∃ ks, p.Match p.scale j (List.replicate n false) ks 0 ∧ p.Aligned j ks := by
  induction t generalizing j n with
  | zero =>
    have same : j%p.period=0 := by simpa using sync
    exact ⟨[],can_stop p j n same,by
      simpa [Aligned,periodSize] using mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero same) p.b⟩
  | succ t ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have next : 0<n+p.period+p.period := by have := p.pos; omega
    obtain ⟨ks,h,aligned⟩ := ih (j+1) _ next (by rwa [show j+1+t=j+(t+1) by omega])
    refine ⟨p.clock j false ++ ks,?_,aligned.tick false⟩
    rw [List.replicate_succ,tick]
    simpa [output,add_assoc] using h

theorem Extinct.realize (run : p.Extinct j q) (live : 0<q.length) :
    ∃ ks, p.Match p.scale j q ks 0 ∧ p.Aligned j ks := by
  induction run with
  | @blank j q base =>
    have := Nat.mod_lt j p.pos
    have period : (j+(p.period-j%p.period))%p.period=0 := by
      rw [Nat.add_mod, Nat.add_mod_mod,Nat.add_sub_of_le this.le,Nat.mod_self]
    rw [(p.blank_iff _ _).mp base]
    exact p.can_wait _ _ _ live period
  | @tick j x w _ ih =>
    have room : 0<(w++p.output j x).length := by
      rw [List.length_append,output_size]
      have := p.pos
      omega
    obtain ⟨ks,next,aligned⟩ := ih room
    exact ⟨_,(p.tick _ _ _ _ _ _).mpr next,aligned.tick x⟩

theorem exact_match (p : Beacon) (w : List ℕ) (valid : ∀ i ∈ w, i<p.period) :
    (∃ ks u, p.Match p.scale 0 (p.initial w) ks u) ↔ Ends p.emit 0 w := by
  rw [← p.initial_iff w valid]
  refine ⟨fun ⟨_,_,hit⟩ => hit.reflect (p.long w),fun run => ?_⟩
  obtain ⟨ks,eq,_⟩ := run.realize (lt_of_lt_of_le (by have := p.pos; omega) (p.long w))
  exact ⟨ks,0,eq⟩

end MatrixMortality.Echo.Beacon
