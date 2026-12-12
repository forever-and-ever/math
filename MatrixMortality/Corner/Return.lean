import MatrixMortality.Corner.Finish

/-! # The first nonempty return is possible exactly on extinction -/

namespace MatrixMortality.Echo.Beacon
open Scale

variable {p : Beacon} {j u : ℕ} {q : List Bool} {ks : List ℕ} {x : Bool}

private theorem program_reset (sync : j%p.period=0) (i : ℕ) :
    p.program (j*p.b+i)=p.program i := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero sync
  rw [mul_right_comm,add_comm]
  clear sync
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,← add_assoc,cycle,ih]

private theorem width (p : Beacon) : 2*p.b ≤ p.periodSize := by
  have := p.even
  have := p.pos
  exact Nat.mul_le_mul_right _ (by omega)

private theorem last_block (hit : p.Return j (x::q) ks u)
    (room : 3*p.periodSize≤p.b*(x::q).length) (len : ks.length=p.b)
    (sync : j%p.period=0) : ks=p.overlay x := by
  have span := width p
  apply List.ext_getElem
  · rw [overlay_length,len]
  · intro i hi _
    have lt := hi.trans_eq len
    have read := hit.scan (by omega) (show i<p.b*(x::q).length by omega)
    have far : p.b+i<p.b*(x::q).length-p.periodSize+elapsed ks u := by omega
    rw [List.getD_append _ _ _ _ hi,program_reset sync,data_head _ _ _ _ lt,
      if_pos hi] at read
    simp only [Stream.delay,len,Nat.add_sub_cancel_left,if_pos far,if_neg
      (show ¬p.b+i<p.b by omega),data_head _ _ _ _ lt,mul_zero,add_zero,sub_zero] at read
    have eq : ks.getD i 0=(p.overlay x).getD i 0 := by
      rw [overlay_digit p x lt]
      exact_mod_cast read
    rwa [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ (by rwa [overlay_length])]
      at eq

private theorem long_output (p : Beacon) (x : Bool) (u : ℕ) :
    p.periodSize+p.b ≤ elapsed (p.overlay x) u := by
  have span := width p
  have ge : (p.clock 0 x).sum≤(p.overlay x).sum := by
    simp only [overlay,clock,focus,List.sum_append,List.sum_cons,List.sum_nil]
    omega
  rw [clock_sum,output_size,mul_add,mul_left_comm p.b 2 p.period,
    mul_comm p.b p.period] at ge
  change 2*p.periodSize+_≤_ at ge
  unfold elapsed
  omega

private theorem last_tail (hit : p.Return j (x::q) ks u)
    (room : 3*p.periodSize≤p.b*(x::q).length) (len : ks.length=p.b)
    (sync : j%p.period=0) : u=0 ∧ q=List.replicate q.length false := by
  have span := width p
  have time : p.periodSize+p.b≤elapsed ks u := by
    rw [last_block hit room len sync]
    exact long_output p x u
  have read (i : ℕ) (early : i<p.b*(x::q).length) (late : p.b ≤ i) :
      ((ks++[u]).getD i 0 : ℤ)=(p.data p.scale (x::q)).digit i := by
    have see := hit.scan (by omega) early
    have far : p.b+i<p.b*(x::q).length-p.periodSize+elapsed ks u := by omega
    rw [program_reset sync,if_neg (by omega : ¬i<ks.length),
      show p.b+(i-ks.length)=i by omega,signal_off p (show ks.length ≤ i by omega)] at see
    simp only [Stream.delay,if_pos far,mul_zero] at see
    omega
  have quiet : q=List.replicate q.length false := by
    refine p.all_blank p.scale q ?_
    intro i h lo
    have see := read (p.b+i) (by rw [List.length_cons,Nat.mul_succ]; omega) (by omega)
    rw [data_tail,List.getD_eq_default _ _ (by simp; omega)] at see
    exact see.symm.trans rfl
  have atEnd := read p.b (by have := p.b_pos; omega) le_rfl
  rw [List.getD_append_right _ _ _ _ len.le, len,Nat.sub_self,← Nat.add_zero p.b,
    data_tail,quiet] at atEnd
  have empty (n : ℕ) : (p.data p.scale (List.replicate n false)).digit 0=0 := by
    cases n with
    | zero => simp [data,Stream.finite,List.getD]
    | succ n =>
      rw [List.replicate_succ,data_head _ _ _ _ p.b_pos]
      simp [bump]
  rw [empty] at atEnd
  exact ⟨by simpa using atEnd,quiet⟩

theorem Return.reflect (hit : p.Return j q ks u) (fire : p.fire 0=some 1)
    (room : 3*p.periodSize≤p.b*q.length) : p.Extinct j q := by
  induction ks using (measure List.length).wf.induction generalizing j q with
  | h ks ih =>
    cases q with
    | nil => exact .blank rfl
    | cons x q =>
      rcases lt_or_ge ks.length (2*p.b) with short|long
      · obtain ⟨n,phase⟩ := hit.sync room short
        obtain ⟨rfl,blank⟩ := last_tail hit room n phase
        rw [last_block hit room n phase,blank] at hit
        cases x with
        | true => exact (p.reject_double fire j phase q.length hit).elim
        | false => exact .blank (by rw [blank,nodes,nodes_blank])
      · have span := width p
        obtain ⟨tail,rfl⟩ := hit.force (by omega) long (by omega)
        have less : tail.length<(p.clock j x++tail).length := by
          rw [List.length_append,clock_length]
          have := p.b_pos
          omega
        refine .tick (ih tail less ((p.return_tick _ _ _ _ _).mp hit) ?_)
        refine room.trans (Nat.mul_le_mul_left _ ?_)
        rw [List.length_append,List.length_cons,output_size]
        have := p.pos
        omega

theorem return_iff (p : Beacon) (large : 8≤p.period) (fire : p.fire 0=some 1) :
    (∃ ks u, (ks≠[] ∨ u≠0) ∧ p.Return 1 p.spark ks u) ↔ p.Extinct 1 p.spark := by
  constructor
  · rintro ⟨ks,u,live,hit⟩
    obtain ⟨tail,rfl⟩ := hit.opening large live
    rw [spark,return_tick] at hit
    refine .tick (hit.reflect fire ?_)
    rw [List.length_append,List.length_replicate,output_size,Bool.toNat_true,periodSize,
      ← mul_assoc,mul_comm _ p.b]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro run
    obtain ⟨ks,matchAt,_⟩ := run.realize (by rw [spark_length]; omega)
    have nonzero : p.clock 0 true≠[] := List.ne_nil_of_length_pos (by
      rw [clock_length]; exact p.b_pos)
    exact ⟨_,0,.inl (by simp [nonzero]),(p.close fire _ _ ks).mpr matchAt⟩

end MatrixMortality.Echo.Beacon
