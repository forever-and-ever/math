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
  let m := f/9
  have dist : (k.fresh i).atV (m::v)=f := by rw [fresh_at]; unfold m; omega
  refine ⟨m::v,?_,(push_at _ _ _).trans h.left,(push_at _ _ _).trans h.right,?_⟩
  · refine ((h.holds.push m).cons ?_).cons ?_
    · rw [move_at,diff_at,push_at,dist]; omega
    · rw [move_at,dist]; omega
  · simp only [Node.second,Series.join_at,Series.push_at,Series.neg_at,Series.slide_at z _ _ hz,
      Series.delay_at z _ _ hz,dist,← sub_eq_add_neg]
    exact step

private theorem Fits.zero (h : t.Fits z x a b v) {u : Series}
    (read : onZero x (k.atV v) d (u.value z v) (t.den.value z v)) :
    Pending z x a b (t.zero k d u) := by
  rcases read with ⟨rfl,run|⟨late,run⟩⟩
  · refine ⟨_,List.mem_cons_self, v, h.toLane ?_⟩
    rw [Series.join_at,Series.neg_at,← sub_eq_add_neg]
    exact run
  · rw [zero,if_pos (by decide)]
    refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,v,(h.toLane ?_).restrict ?_⟩
    · rw [Series.join_at,Series.neg_at,← sub_eq_add_neg]
      exact run
    · rw [move_at]; omega

private theorem present {b : Bool} {t : Node} (ok : b) : t∈offer b t := by simp [offer,ok]

private theorem Fits.cycle (hz : (z : Rat)≠0) (h : t.Fits z x a b v) {u : Series} {i : Int}
    (read : onCycle z x i (k.atV v) d (u.value z v) (t.den.value z v)) :
    Pending z x a b (t.cycle i k d u) := by
  let r := u.join (t.den.scale (-d))
  have residual : r.value z v=u.value z v-d*t.den.value z v := by
    rw [Series.join_at,Series.scale_at,Int.cast_neg,neg_mul,sub_eq_add_neg]
  simp only [Pending,Node.cycle,List.mem_append]
  rcases read with ⟨ok,p⟩|⟨one,mark,p⟩|⟨neg,mark,p⟩|⟨neg,p⟩
  · refine ⟨_,.inl (.inl (.inl (present ok))),v,h.toLane ?_⟩
    rwa [residual]
  · refine ⟨_,.inl (.inl (.inr (present (by simp [one,mark])))),v,h.toLane ?_⟩
    rw [Series.neg_at,residual,Series.join_at,Series.neg_at,Series.slide_at z _ _ hz,
      zpow_one,residual,← sub_eq_add_neg]
    exact p
  · refine ⟨_,.inl (.inr (present (by simp [neg,mark]))),v,h.toLane ?_⟩
    rw [Series.neg_at,residual,Series.join_at,Series.neg_at,residual,← sub_eq_add_neg]
    exact p
  · exact ⟨_,.inr (present (by simp [neg])),h.second hz p⟩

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
  | initial =>
    rw [lane] at e
    exact (reserve (by rw [lane]; rfl)).zero e
  | bare =>
    rw [lane] at e
    exact h.zero e
  | armed =>
    rw [lane] at e
    have eq := k.phase v
    simp only [eq] at e
    exact (reserve (by rw [lane]; rfl)).cycle hz e
  | scan i =>
    rw [lane] at e
    have eq : (i+k.atV v)%9=(i+k.c)%9 := by have := k.phase v; omega
    simp only [eq] at e
    exact h.cycle hz e
  | echo =>
    rw [lane] at e
    obtain ⟨rfl,run⟩ := e
    refine ⟨_,present (by decide),v,(reserve (by rw [lane]; rfl)).toLane ?_⟩
    rw [Series.join_at,Series.neg_at,← sub_eq_add_neg]
    exact run
  | pay third =>
    rw [lane] at e
    obtain ⟨rfl,phase,len⟩ := e
    rw [k.phase] at phase
    exact ⟨_,present (by simp [phase]),v,h.restrict (by rw [move_at]; omega)⟩

end Planar.Sieve.Calendar.Node
