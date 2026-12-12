import MatrixMortality.Corner.Window

/-!
# The two moving ends

Outside the overlap at the initial cell, a sufficiently long word must read
one whole clock. A shorter one must end exactly one cell beyond a period
boundary, since the digit 2 belongs only to the start of a period.
-/

namespace MatrixMortality.Echo.Beacon
open Scale

variable {p : Beacon} {i j u : ℕ} {q : List Bool} {ks : List ℕ}

theorem Return.scan (hit : p.Return j q ks u) (room : p.periodSize ≤ p.b*q.length)
    (live : i<p.b*q.length) :
    ((ks++[u]).getD i 0 : ℤ) = (p.program (j*p.b+i):ℤ) +
        (p.data p.scale q).digit i -
      (if i<ks.length then 0 else (p.program (p.b+(i-ks.length)) : ℤ)) +
      ((p.data p.scale [true]).delay ks.length).digit (p.b+i) +
      polarity j ks u*((p.data p.scale [true,true]).delay
        (p.b*q.length-p.periodSize+elapsed ks u)).digit (p.b+i) := by
  simpa only [Nat.add_sub_cancel_left,if_neg (by omega : ¬p.b+i<p.b),
    Nat.add_lt_add_iff_left,Nat.add_sub_add_left] using
    hit.digits room (Nat.add_lt_add_left live p.b)

theorem Return.force {x : Bool} (hit : p.Return j (x::q) ks u)
    (room : p.periodSize ≤ p.b*(x::q).length) (long : 2*p.b≤ks.length)
    (far : 2*p.b≤p.b*(x::q).length-p.periodSize+elapsed ks u) :
    ∃ tail, ks=p.clock j x++tail := by
  have head : ks.take p.b=p.clock j x := by
    apply List.ext_getElem
    · rw [List.length_take,clock_length,min_eq_left (by omega)]
    · intro i _ lt
      rw [clock_length] at lt
      have early : i<p.b*(x::q).length := by rw [List.length_cons,Nat.mul_succ]; omega
      have small : i<ks.length := by omega
      have same := hit.scan room early
      rw [if_pos small,sub_zero,List.getD_append _ _ _ _ small,data_head _ _ _ _ lt] at same
      simp only [Stream.delay,if_pos (show p.b+i<ks.length by omega),
        if_pos (show p.b+i<p.b*(x::q).length-p.periodSize+elapsed ks u by omega),
        mul_zero,add_zero] at same
      have raw : ks.getD i 0 = (p.clock j x).getD i 0 := by
        rw [digit p j x lt]
        exact_mod_cast same
      rw [List.getElem_take]
      rwa [List.getD_eq_getElem _ _ small,List.getD_eq_getElem _ _ (by rwa [clock_length])]
        at raw
  exact ⟨ks.drop p.b,by rw [← head,List.take_append_drop]⟩

private theorem lone (p : Beacon) (i : ℕ) (high : p.b ≤ i) :
    (p.data p.scale [true]).digit i = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [data_tail]
  simp [data,Stream.finite,List.getD]

theorem signal_off (p : Beacon) {n i : ℕ} (h : n ≤ i) :
    ((p.data p.scale [true]).delay n).digit (p.b+i)=0 := by
  simp only [Stream.delay,if_neg (by omega : ¬p.b+i<n)]
  exact lone _ _ (by omega)

theorem Return.sync (hit : p.Return j q ks u) (room : 3*p.periodSize ≤ p.b*q.length)
    (short : ks.length<2*p.b) :
    ks.length=p.b ∧ j%p.period=0 := by
  let i := ks.length+(p.periodSize-p.b)
  have cells := p.pos
  have large := p.even
  have pos := p.b_pos
  have span : 2*p.b≤p.periodSize :=
    Nat.mul_le_mul_right _ (by omega)
  have late : ks.length < i := by unfold i; omega
  have read := hit.scan (by omega) (show i<p.b*q.length by unfold i; omega)
  have marker : p.program (p.b+(i-ks.length))=2 := by
    rw [show p.b+(i-ks.length)=p.periodSize by unfold i; omega]
    exact (p.limits _).2.mpr (dvd_refl _)
  have far : p.b+i<p.b*q.length-p.periodSize+elapsed ks u := by unfold i; omega
  rw [List.getD_eq_default _ _ (by simp; omega),if_neg (by omega),marker,
    signal_off p late.le] at read
  simp only [Stream.delay,if_pos far,mul_zero,add_zero] at read
  have loc : p.program (j*p.b+i)=2 := by
    have := p.wide
    rcases p.data_range p.scale q i with z|z <;> omega
  have aligns := (p.limits _).2.mp loc
  have commute : (j*p.b+i)+p.b=j*p.b+ks.length+p.periodSize := by unfold i; omega
  have divides : p.b ∣ ks.length := by
    have total := dvd_trans (dvd_mul_left p.b p.period) aligns
    have add := dvd_add total (dvd_refl p.b)
    rw [commute] at add
    exact (Nat.dvd_add_right (dvd_mul_left p.b j)).mp
      ((Nat.dvd_add_left (dvd_mul_left p.b p.period)).mp add)
  have nonzero : ks.length≠0 := by
    intro none
    have early := hit.digits (by omega) (show p.h<p.b+p.b*q.length by
      have := p.enough; omega)
    have far : p.h<p.b*q.length-p.periodSize+elapsed ks u := by have := p.enough; omega
    have h : p.h<p.b := by have := p.enough; omega
    simp only [Stream.delay,none,add_zero,if_pos h,if_pos far,mul_zero,Nat.sub_zero,
      if_neg (Nat.not_lt_zero _),data_head _ _ _ _ h,bump,true_or,if_true,Bool.toNat_true,
      mul_one] at early
    omega
  obtain ⟨a,ha⟩ := divides
  have n : ks.length=p.b := by
    have le : a<2 := by
      rw [ha,mul_comm p.b] at short
      exact Nat.lt_of_mul_lt_mul_right short
    rcases (by omega : a=0 ∨ a=1) with h|h
    · rw [h,mul_zero] at ha
      exact (nonzero ha).elim
    · simpa [h] using ha
  have endAt : i=p.periodSize := by unfold i; omega
  rw [endAt] at aligns
  have cancel := (Nat.dvd_add_left (dvd_refl p.periodSize)).mp aligns
  exact ⟨n,Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_right pos cancel)⟩

end MatrixMortality.Echo.Beacon
