import Planar.Tickets

/-! # Every admissible transition has a child -/

namespace Planar.Sieve.Calendar.Node
open Form

variable {z a b d : Int} {x : Live} {t : Node} {v : List Int} {k : Form}

/-- Feasibility of at least one pending region. -/
def Pending (z : Int) (x : Live) (a b : Int) (ts : List Node) :=
  ∃ t ∈ ts, t.occurs z x a b

theorem Fits.restrict (h : t.Fits z x a b v) {p : Form} (hp : 0≤p.atV v) :
    (t.restrict p).Fits z x a b v := ⟨h.holds.cons hp,h.left,h.right,h.hit⟩

theorem Fits.toLane (h : t.Fits z x a b v) {l : Band} {u w : Series}
    (hit : x l (u.value z v) (w.value z v)) : (t.toLane l u w).Fits z x a b v :=
  ⟨h.holds,h.left,h.right,hit⟩

private theorem Fits.second (hz : (z : Rat)≠0) (h : t.Fits z x a b v) {u : Series} {i : Int}
    (read : tested z x i (k.atV v) (u.value z v) (t.den.value z v)) :
    (t.second i k u).occurs z x a b := by
  obtain ⟨f,lo,hi,r,step⟩ := read
  let m := f/7
  have dist : (k.fresh ((i-1)%7)).atV (m::v)=f := by rw [fresh_at]; unfold m; omega
  refine ⟨m::v,?_,(push_at _ _ _).trans h.left,(push_at _ _ _).trans h.right,?_⟩
  · refine ((h.holds.push m).cons ?_).cons ?_
    · rw [diff_at,push_at,dist]; omega
    · rw [move_at,dist]; omega
  · simp only [Node.second,Series.join_at,Series.push_at,Series.delay_at z _ _ hz,dist]
    exact step

private theorem present {b : Bool} {t : Node} (ok : b) : t∈offer b t := by simp [offer,ok]

private theorem Fits.cycle (hz : (z : Rat)≠0) (h : t.Fits z x a b v) {u : Series}
    {i : Int} {q : Bool} (read : onCycle z x q i (k.atV v) d (u.value z v) (t.den.value z v)) :
    Pending z x a b (t.cycle q i k d u) := by
  let r := u.join (t.den.scale (-d))
  have residual : r.value z v=u.value z v-d*t.den.value z v := by
    rw [Series.join_at,Series.scale_at,Int.cast_neg,neg_mul,sub_eq_add_neg]
  simp only [Pending,Node.cycle,List.mem_append]
  rcases read with ⟨ok,p⟩|⟨zero,one,mark,p⟩|⟨zero,neg,mark,p⟩|⟨yes,one,mark,p⟩|⟨yes,p⟩
  · refine ⟨_,.inl (.inl (.inl (.inl (present ok)))),v,h.toLane ?_⟩
    rwa [residual]
  · refine ⟨_,.inl (.inl (.inl (.inr (present ?_)))),v,h.toLane ?_⟩
    · simp [zero,one,mark]
    · rwa [Series.neg_at,residual]
  · refine ⟨_,.inl (.inl (.inr (present ?_))),v,h.toLane ?_⟩
    · simp [zero,neg,mark]
    · rwa [residual,Series.neg_at]
  · refine ⟨_,.inl (.inr (present ?_)),v,h.toLane ?_⟩
    · simp [yes,one,mark]
    · rwa [Series.neg_at,residual]
  · exact ⟨_,.inr (present yes),h.second hz p⟩

theorem Fits.next (hz : (z : Rat)≠0) (h : t.Fits z x a b v)
    (read : event z x t.lane (k.atV v) d ((t.num.align k).value z v) (t.den.value z v)) :
    Pending z x a b (t.children k d) := by
  obtain ⟨guard,e⟩ := read
  have reserve (ok : t.lane.reserved) : (t.restrict (k.move (-5))).Fits z x a b v := by
    refine h.restrict ?_
    have := guard ok
    rw [move_at]; omega
  unfold children
  cases lane : t.lane with
  | row q i fresh =>
    rw [lane] at e
    have eq : (i+k.atV v)%7=(i+k.c)%7 := by have := k.phase v; omega
    simp only [eq] at e
    cases fresh with
    | true => exact (reserve (by rw [lane]; rfl)).cycle hz e
    | false => exact h.cycle hz e
  | pay =>
    rw [lane] at e
    obtain ⟨f,lo,hi,r,step⟩ := e
    let m := f/7
    have dist : (k.fresh 1).atV (m::v)=f := by rw [fresh_at]; unfold m; omega
    refine ⟨_,List.mem_cons_self,m::v,?_,(push_at _ _ _).trans h.left,
      (push_at _ _ _).trans h.right,?_⟩
    · refine ((h.holds.push m).cons ?_).cons ?_
      · rw [move_at,diff_at,push_at,scale_at,dist]; omega
      · rw [move_at,dist]; omega
    · simp only [pay,Series.join_at,Series.neg_at,Series.delay_at z _ _ hz,
        Series.push_at,diff_at,push_at,scale_at,dist,← sub_eq_add_neg]
      exact step
  | table i =>
    rw [lane] at e
    obtain ⟨rfl,next⟩ := e
    have eq : (i+k.atV v)%7=(i+k.c)%7 := by have := k.phase v; omega
    rw [eq] at next
    by_cases stop : (i+k.c)%7=0
    · simp only [bne_self_eq_false,stop,beq_self_eq_true,if_true]
      exact ⟨_,List.mem_cons_self,v,h⟩
    simp only [bne_self_eq_false,if_false,beq_iff_eq,stop]
    refine ⟨_,List.mem_cons_self,v,h.toLane ?_⟩
    rw [Series.join_at,Series.neg_at,← sub_eq_add_neg]
    exact next stop

end Planar.Sieve.Calendar.Node
