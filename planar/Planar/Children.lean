import Planar.Tickets

/-! # Every admissible transition has a child -/

namespace Planar.Sieve.Calendar.Node
open Form

variable {z : R} {beat a b d : Int} {x : Live} {t : Node} {v : List Int} {k : Form}

/-- Feasibility of at least one pending region. -/
def Pending (z : R) (beat : Int) (x : Live) (a b : Int) (ts : List Node) :=
  ∃ t ∈ ts, t.occurs z beat x a b

theorem Fits.restrict (h : t.Fits z beat x a b v) {p : Form} (hp : 0≤p.atV v) :
    (t.restrict p).Fits z beat x a b v := ⟨h.holds.cons hp,h.left,h.right,h.rhythm,h.hit⟩

theorem Fits.toLane (h : t.Fits z beat x a b v) {l : Band} {u w : Series}
    (hit : x l (u.value z v) (w.value z v)) : (t.toLane l u w).Fits z beat x a b v :=
  ⟨h.holds,h.left,h.right,h.rhythm,hit⟩

private theorem Fits.pause (hz : (z : Rat)≠0) (h : t.Fits z beat x a b v) {u : Series}
    {m r : Int} (lo : 4*beat<m) (hi : 4*beat<k.atV v-m) (res : m%82=(k.atV v-r)%82)
    (step : x .reflection ((z : Rat)^m*u.value z v) (t.den.value z v)) :
    (t.pause k u r).occurs z beat x a b := by
  let l := m/82
  have dist : (k.fresh ((k.c-r)%82)).atV (l::v)=m := by
    rw [fresh_at]; have := k.phase v; unfold l; omega
  refine ⟨l::v,?_,(push_at _ _ _).trans h.left,(push_at _ _ _).trans h.right,
    (push_at _ _ _).trans h.rhythm,?_⟩
  · refine ((h.holds.push l).cons ?_).cons ?_
    · rw [room,move_at,diff_at,scale_at,diff_at,push_at,push_at,dist,h.rhythm]; omega
    · rw [room,move_at,diff_at,scale_at,push_at,dist,h.rhythm]; omega
  · simp only [Node.pause,Series.delay_at z _ _ hz,dist,Series.push_at]
    exact step

theorem Fits.options (hz : (z : Rat)≠0) (h : t.Fits z beat x a b v) {u : Series}
    (read : burst z beat x (k.atV v) d (u.value z v) (t.den.value z v)) :
    Pending z beat x a b (t.options k d u) := by
  have same : k.atV v%41=k.c%41 := by have := k.phase v; omega
  have odd : k.atV v%2=k.c%2 := by have := k.phase v; omega
  unfold Node.options
  split
  · exact ⟨_,List.mem_cons_self,v,h⟩
  next spare =>
    rcases read with stop|⟨j,rule,hit⟩
    · exact False.elim (spare (same ▸ stop))
    have color : polarity (k.atV v)=polarity k.c := by rw [polarity,odd]; rfl
    rw [same,color] at rule
    simp only [rule]
    rcases hit with ⟨even,step⟩|⟨f,lo,modulo,hi,step⟩
    · rw [if_pos (odd ▸ even)]
      refine ⟨_,List.mem_cons_self,v,h.toLane ?_⟩
      simp only [Series.join_at,Series.neg_at,Series.scale_at,Series.delay_at z _ _ hz,
        ← sub_eq_add_neg]
      exact step
    · let l := f/82
      have dist : (k.fresh (tint k.c)).atV (l::v)=f := by
        rw [fresh_at]; have := k.phase v; unfold tint at modulo ⊢; unfold l; omega
      refine ⟨_,List.mem_append_right _ List.mem_cons_self,l::v,?_,(push_at _ _ _).trans h.left,
        (push_at _ _ _).trans h.right,(push_at _ _ _).trans h.rhythm,?_⟩
      · refine ((h.holds.push l).cons ?_).cons ?_
        · rw [diff_at,diff_at,scale_at,push_at,push_at,dist,h.rhythm,← odd]; omega
        · rw [room,move_at,diff_at,scale_at,push_at,dist,h.rhythm]; omega
      · simp only [Node.sweep,Series.join_at,Series.neg_at,Series.push_at,Series.scale_at,
          Series.delay_at z _ _ hz,dist,h.rhythm,plus_at,Int.cast_neg,Int.cast_mul]
        simp only [color] at step
        convert step using 1 <;> ring

theorem Fits.next (hz : (z : Rat)≠0) (h : t.Fits z beat x a b v)
    (read : event z beat x t.lane (k.atV v) d ((t.num.align k).value z v) (t.den.value z v)) :
    Pending z beat x a b (t.children k d) := by
  obtain ⟨guard,e⟩ := read
  have reserve : (t.restrict (room k t.beat)).Fits z beat x a b v :=
    h.restrict (by rw [room,move_at,diff_at,scale_at,h.rhythm]; omega)
  simp only [Pending,children,List.mem_append]
  rcases e with ⟨j,read,step⟩|⟨r,wait,m,lo,hi,res,step⟩|⟨reflection,run⟩|pay
  · rw [k.phase v] at read
    rw [read]
    refine ⟨_,.inl (.inl (.inl List.mem_cons_self)),v,reserve.toLane ?_⟩
    rw [Series.join_at,Series.scale_at,Int.cast_neg,neg_mul,← sub_eq_add_neg]
    exact step
  · rw [wait]
    exact ⟨_,.inl (.inl (.inr List.mem_cons_self)),reserve.pause hz lo hi res step⟩
  · rw [if_pos reflection]
    obtain ⟨_,mem,fit⟩ := reserve.options hz run
    exact ⟨_,.inl (.inr mem),fit⟩
  · rw [if_pos pay]
    exact ⟨_,.inr List.mem_cons_self,v,reserve⟩

end Planar.Sieve.Calendar.Node
