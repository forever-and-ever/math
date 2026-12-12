import MatrixMortality.Corner.Cursor

/-!
# The first cell

The output correction can overlap the first read. It is a multiple of b,
so it cannot hide the synchronizer. Of three ordinary waits two must survive
the overlap, and those two already put the entire correction out of reach.
-/

namespace MatrixMortality.Echo.Beacon
open Scale

/-- One mark at row 1, with a period of tape including the mark. -/
def spark (p : Beacon) := true :: List.replicate (p.period-1) false

theorem spark_length (p : Beacon) : p.spark.length=p.period := by
  have := p.pos
  simp [spark]
  omega

theorem spark_height (p : Beacon) : p.b*p.spark.length=p.periodSize := by
  rw [spark_length,mul_comm,periodSize]

variable {p : Beacon} {u i : ℕ} {ks : List ℕ}

private theorem clear_wait (hit : p.Return 1 p.spark ks u) (none : ks.length=0) :
    u=0 := by
  have h : p.h<p.b := by have := p.enough; omega
  have early := hit.digits (le_of_eq p.spark_height.symm) (show p.h<p.b+p.b*p.spark.length
    by omega)
  have := p.b_pos
  have zero : ks=[] := List.length_eq_zero_iff.mp none
  by_contra bad
  have off : ((p.data p.scale [true,true]).delay u).digit p.h=0 := by
    simp only [Stream.delay]
    split
    · rfl
    · rw [p.data_head _ _ _ (by omega)]
      simp [bump,show p.h-u≠p.h by have := p.h_big; omega,show p.h-u≠p.h+1 by omega]
  rw [spark_height,Nat.sub_self,zero_add,zero,show elapsed [] u=u by simp [elapsed],off] at early
  simp only [List.length_nil,Stream.delay,if_pos h,add_zero,if_neg (Nat.not_lt_zero _),
    Nat.sub_zero,data_head _ _ _ _ h,bump,true_or,if_true,Bool.toNat_true,mul_one,mul_zero]
    at early
  omega

private theorem size (hit : p.Return 1 p.spark ks u) (large : 8≤p.period)
    (live : ks.length≠0) : 2*p.b≤ks.length := by
  by_contra! short
  let t := p.periodSize-p.b
  have b := p.wide
  have span : 8*p.b≤p.periodSize := Nat.mul_le_mul_right _ large
  have len : ks.length<t := by unfold t; omega
  have endAt : p.b+t=p.periodSize := by unfold t; omega
  have read := hit.scan (le_of_eq p.spark_height.symm)
    (show t<p.b*p.spark.length by rw [spark_height]; omega)
  have mark : p.program p.periodSize=2 := (p.limits _).2.mpr (dvd_refl _)
  rw [List.getD_eq_default _ _ (by simp; omega),one_mul,endAt,mark,if_neg (by omega),
    ← endAt,signal_off p len.le,endAt] at read
  let e := (p.data p.scale [true,true]).delay
    (p.b*p.spark.length-p.periodSize+elapsed ks u)
  have pair : e.digit p.periodSize=0 ∨ e.digit p.periodSize=p.b := by
    simp only [e,Stream.delay]
    split
    · exact .inl rfl
    · exact p.data_range _ _ _
  have same : p.program (p.b+(t-ks.length))=2 := by
    have lim := (p.limits (p.b+(t-ks.length))).1
    have sign := polarity_abs 1 ks u
    have pm := (abs_eq (by decide : (0:ℤ)≤1)).mp sign
    dsimp only [e] at pair
    rcases pm with h|h <;> rw [h] at read <;>
      simp only [one_mul,neg_one_mul] at read <;>
      rcases pair with z|z <;> rcases p.data_range p.scale p.spark t with a|a <;> omega
  have align := (p.limits _).2.mp same
  have top : p.b+(t-ks.length)<p.periodSize := by omega
  exact (Nat.not_dvd_of_pos_of_lt (by omega : 0<p.b+(t-ks.length)) top) align

private theorem regular (large : 8≤p.period) (lo : 2 ≤ i) (hi : i≤6) :
    p.program (p.b+i)=p.b := by
  have := p.wide
  have offset : p.front 1=[0] := by simp [front,Nat.mod_eq_of_lt (by omega : 1<p.period)]
  have wait : 6<p.before 1 := by unfold before; omega
  have count : 6 < (p.left 1).length := by have := p.left_length 1; have := p.h_big; omega
  have fit : i < (p.left 1 ++ p.focus 1 false).length := by simp; omega
  rw [← one_mul p.b,p.slice 1 (by omega),clock,List.getD_append _ _ _ _ fit,
    List.getD_append _ _ _ _ (by omega)]
  let head := p.front 1 ++ [p.h+1-(p.front 1).sum]
  have two : head.length=2 := by simp [head,offset]
  change ((head++List.replicate (p.before 1) p.b)++_).getD i 0=_
  rw [List.getD_append _ _ _ _ (by simp; omega),List.getD_append_right _ _ _ _ (by omega)]
  simp [List.getD,show i-head.length<p.before 1 by omega]

private theorem forced (hit : p.Return 1 p.spark ks u) (large : 8≤p.period)
    (long : 2*p.b≤ks.length) (lo : 2 ≤ i) (hi : i≤6)
    (free : p.b+i≠elapsed ks u+p.h ∧ p.b+i≠elapsed ks u+p.h+1) :
    ks.getD i 0=p.b := by
  have := p.wide
  have far := p.h_big
  have low : i<p.b := by omega
  have off : ((p.data p.scale [true,true]).delay (elapsed ks u)).digit (p.b+i)=0 := by
    simp only [Stream.delay]
    split
    · rfl
    · by_cases first : p.b+i-elapsed ks u<p.b
      · rw [p.data_head _ _ _ first,bump,if_neg (by omega)]
        simp
      · obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le (le_of_not_gt first)
        rw [ea,data_tail,data_head _ _ _ _ (show a<p.b by omega),bump,if_neg (by omega)]
        simp
  have high : i<p.b*p.spark.length := by
    rw [spark_height]
    exact low.trans_le (Nat.le_mul_of_pos_left _ p.pos)
  have read := hit.scan (le_of_eq p.spark_height.symm) high
  have start : (p.data p.scale p.spark).digit i=0 := by
    rw [spark,data_head _ _ _ _ low,bump,if_neg (by omega)]
    rfl
  rw [spark_height,Nat.sub_self,zero_add,off,mul_zero,add_zero,one_mul,regular large lo hi,
    start,if_pos (by omega),List.getD_append _ _ _ _ (by omega)] at read
  simp only [Stream.delay,if_pos (by omega : p.b+i<ks.length)] at read
  exact_mod_cast (show (ks.getD i 0:ℤ)=p.b by omega)

private theorem some_waits (xs : List ℕ) (len : 7≤xs.length) :
    xs.getD 2 0 + xs.getD 4 0 + xs.getD 6 0 ≤ xs.sum := by
  match xs with
  | a::b::c::d::e::f::g::rest =>
    simp [List.getD]
    omega
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] =>
    simp at len

theorem Return.opening (hit : p.Return 1 p.spark ks u) (large : 8≤p.period)
    (live : ks≠[] ∨ u≠0) : ∃ tail, ks=p.clock 1 true++tail := by
  have active : ks.length≠0 :=
    fun z => live.elim (· (List.length_eq_zero_iff.mp z)) (· (clear_wait hit z))
  have n := size hit large active
  have b := p.wide
  have gap := some_waits ks (by omega)
  have lower : 2*p.b≤elapsed ks u := by
    have choice (i : ℕ) (lo : 2 ≤ i) (hi : i≤6) :
        ks.getD i 0=p.b ∨ p.b+i=elapsed ks u+p.h ∨ p.b+i=elapsed ks u+p.h+1 :=
      or_iff_not_imp_right.mpr (fun bad => forced hit large n lo hi (by omega))
    have first := choice 2 (by decide) (by decide)
    have middle := choice 4 (by decide) (by decide)
    have last := choice 6 (by decide) (by decide)
    have sum : ks.sum≤elapsed ks u := Nat.le_add_right _ _
    omega
  exact hit.force (le_of_eq p.spark_height.symm) n (by omega)

end MatrixMortality.Echo.Beacon
