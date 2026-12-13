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

private theorem Fits.second (hz : (z : Rat)≠0) (h : t.Fits z x a b v) {u : Series}
    (read : tested z x (k.atV v) (u.value z v) (t.den.value z v)) :
    (t.second k u).occurs z x a b := by
  obtain ⟨f,lo,hi,r,step⟩ := read
  let m := f/7
  have dist : (k.fresh ((k.c-3)%7)).atV (m::v)=f := by rw [fresh_at]; have := k.phase v; unfold m; omega
  refine ⟨m::v,?_,(push_at _ _ _).trans h.left,(push_at _ _ _).trans h.right,?_⟩
  · refine ((h.holds.push m).cons ?_).cons ?_
    · rw [move_at,diff_at,push_at,dist]; omega
    · rw [move_at,dist]; omega
  · simp only [Node.second,Series.join_at,Series.neg_at,← sub_eq_add_neg,Series.push_at,Series.delay_at z _ _ hz,dist]
    exact step

private theorem present {b : Bool} {t : Node} (ok : b) : t∈offer b t := by simp [offer,ok]

theorem Fits.next (hz : (z : Rat)≠0) (h : t.Fits z x a b v)
    (read : event z x t.lane (k.atV v) d ((t.num.align k).value z v) (t.den.value z v)) :
    Pending z x a b (t.children k d) := by
  obtain ⟨guard,e⟩ := read
  let s := if t.lane==.split then t.restrict (k.move (-5)) else t
  have reserve : s.Fits z x a b v := by
    unfold s
    split
    · next yes => exact h.restrict (by rw [move_at]; have := guard (eq_of_beq yes); omega)
    · exact h
  let u := t.num.align k
  let r := u.join (t.den.scale (-d))
  have residual : r.value z v=u.value z v-d*t.den.value z v := by
    rw [Series.join_at,Series.scale_at,Int.cast_neg,neg_mul,sub_eq_add_neg]
  simp only [Pending,children,List.mem_append]
  rcases e with ⟨j,read,step⟩|⟨wait,test⟩|⟨pay,phase⟩|⟨timer,phase⟩
  · rw [k.phase v] at read
    rw [read]
    refine ⟨_,.inl (.inl List.mem_cons_self),v,reserve.toLane ?_⟩
    have change : (if j.shear then t.den.join r.neg else t.den).value z v =
        if j.shear then t.den.value z v-r.value z v else t.den.value z v := by
      split
      · rw [Series.join_at,Series.neg_at,← sub_eq_add_neg]
      · rfl
    change x j (r.value z v) ((if j.shear then t.den.join r.neg else t.den).value z v)
    rw [change,residual]
    exact step
  · have same : s.den=t.den := by unfold s; split <;> rfl
    rw [← same] at test
    exact ⟨_,.inl (.inr (present wait)),reserve.second hz test⟩
  · rw [k.phase v] at phase
    exact ⟨_,.inr (present (by simp [pay,phase])),v,h⟩
  · rw [k.phase v] at phase
    exact ⟨_,.inr (present (by simp [timer,phase])),v,h⟩

end Planar.Sieve.Calendar.Node
