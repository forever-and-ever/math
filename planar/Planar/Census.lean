import Planar.Children

/-!
# Soundness of the pulse certificate

The invariant is existential: a successful run either has one of
the listed outcomes, or realizes some node still on the stack.
Only closing an exact symbolic expression can discharge a live node.
-/

namespace Planar.Sieve.Calendar.Node
open Form Region Planar.Shuttle

variable {A : Subring Rat} {z : R} {beat a b d : Int} {x : Live} {t : Node} {v : List Int} {k : Form}

theorem identity_at (t : Node) (v : List Int) : t.identity.atV v=0 := by
  rw [identity,scale_at,zero_mul]

private theorem Fits.close (h : t.Fits z beat x a b v) {e : Ratio}
    (ok : t.matchesEnd) (eq : (t.claim e).atV v=0) : Landings z x a b := by
  simp only [matchesEnd,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨side,line⟩,den⟩ := ok
  constructor
  · cases e <;> simp only [claim,Ratio.num,diff_at,scale_at,h.left,h.right] at eq <;> omega
  · simpa [side,line,den,Series.value,identity_at,h.left] using h.hit

private theorem Fits.expose (hz : (z : Rat)≠0) (mem : (z : Rat) ∈ A)
    (law : OffRegisterLaw z beat x A)
    (h : t.Fits z beat x a b v) {p w} (ok : t.front k d p w) :
    4*beat<k.atV v ∧ Pending z beat x a b (t.children k d) := by
  simp only [front,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pos,nz⟩,small⟩,first⟩,rest⟩,num⟩,den⟩,guard⟩ := ok
  have len := cert h.holds pos
  rw [move_at] at len
  have live := h.hit
  rw [Series.align_at z v t.num hz k] at live
  obtain ⟨i,e⟩ := Series.isolate mem h.holds rest
  rw [first] at e
  have safe : offRegister t.lane (k.atV v) := by
    have phase := k.phase v
    have same (r : Int) : (k.atV v-r)%41=(k.c-r)%41 := by omega
    have base : k.atV v%41=k.c%41 := by omega
    unfold offRegister at guard ⊢
    cases w : waitFor t.lane with
    | none => simpa only [w,base] using guard
    | some r => simpa only [w,base,same] using guard
  have pulse := law _ _ safe _ _ _ (by omega) nz small ⟨i,e⟩
    (Series.budget hz v (by rw [Series.mass_align]; exact num)) (Series.budget hz v den) live
  exact ⟨pulse.1,h.next hz pulse⟩

theorem Fits.advance (hz : (z : Rat)≠0) (mem : (z : Rat) ∈ A)
    (law : OffRegisterLaw z beat x A)
    (h : t.Fits z beat x a b v) {r : Ticket} {ts : List Node}
    (check : t.step r=some ts) : Landings z x a b ∨ Pending z beat x a b ts := by
  cases r with
  | void p =>
    rw [step] at check
    split at check
    · rename_i ok
      have absurd := cert h.holds ok
      rw [move_at,identity_at] at absurd
      omega
    · contradiction
  | bisect p =>
    obtain rfl := Option.some.inj check
    rcases le_or_gt 0 (p.atV v) with ge|lt
    · exact .inr ⟨_,List.mem_cons_self,v,h.restrict ge⟩
    · exact .inr ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,v,
        h.restrict (by rw [opposite_at]; omega)⟩
  | fuse p q u w =>
    rw [step] at check
    split at check
    · rename_i ok
      obtain rfl := Option.some.inj check
      obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp ok
      have left := cert h.holds lo
      have right := cert h.holds hi
      rw [diff_at] at left right
      have eq : p.atV v=q.atV v := by omega
      refine .inr ⟨_,List.mem_cons_self,v,h.holds,h.left,h.right,h.rhythm,?_⟩
      simpa only [rename,Series.fuse_at z v _ eq] using h.hit
    · contradiction
  | pulse k d p w shut =>
    simp only [step.eq_def] at check
    split at check
    · rename_i ok
      obtain ⟨room,next⟩ := h.expose hz mem law ok
      cases shut with
      | none =>
        obtain rfl := Option.some.inj check
        exact .inr next
      | some hi =>
        dsimp only at check
        split at check
        · rename_i small
          have := cert h.holds small
          rw [diff_at,scale_at,h.rhythm] at this
          omega
        · contradiction
    · contradiction
  | close e u w =>
    rw [step] at check
    split at check
    · rename_i ok
      simp only [Bool.and_eq_true] at ok
      have lo := cert h.holds ok.1.2
      have hi := cert h.holds ok.2
      rw [scale_at] at hi
      exact .inl (h.close (e := e) ok.1.1 (by omega))
    · contradiction

theorem discharge (hz : (z : Rat)≠0) (mem : (z : Rat) ∈ A)
    (law : OffRegisterLaw z beat x A) {ts : List Node}
    (live : Pending z beat x a b ts) {script : List Ticket} (ok : replay script ts=some []) :
    Landings z x a b := by
  induction script generalizing ts with
  | nil =>
    obtain rfl := Option.some.inj ok
    obtain ⟨_,bad,_⟩ := live
    exact False.elim (List.not_mem_nil bad)
  | cons p rest ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [replay] at ok
      cases row : t.step p with
      | none => simp [row] at ok
      | some ns =>
        rw [row] at ok
        obtain ⟨y,member,v,fit⟩ := live
        rcases List.mem_cons.mp member with rfl|old
        · rcases fit.advance hz mem law row with hit|⟨i,inList,occurs⟩
          · exact hit
          · exact ih ⟨i,List.mem_append_left _ inList,occurs⟩ ok
        · exact ih ⟨y,List.mem_append_right _ old,v,fit⟩ ok

theorem start (ph : 0<beat) (clock : beat%82=41) (pa : 4*beat<a) (big : 4*beat<b)
    (hit : x .reflection ((z : Rat)^a*d) (1+(z : Rat)^(a+b))) :
    (root (a%82) (b%82) d).occurs z beat x a b := by
  let t := root (a%82) (b%82) d
  let v := [a/82,b/82,beat/82]
  have ha : t.a.atV v=a := by
    change a%82+82*(1*(a/82)+(0*(b/82)+(0*(beat/82)+0)))=a
    omega
  have hb : t.b.atV v=b := by
    change b%82+82*(0*(a/82)+(1*(b/82)+(0*(beat/82)+0)))=b
    omega
  have ht : t.beat.atV v=beat := by
    change 41+82*(0*(a/82)+(0*(b/82)+(1*(beat/82)+0)))=beat
    omega
  refine ⟨v,?_,ha,hb,ht,?_⟩
  · change Holds [room t.a t.beat,room t.b t.beat,t.beat.move (-1)] v
    simp only [Holds,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl|rfl)
    · rw [room,move_at,diff_at,scale_at,ht,ha]; omega
    · rw [room,move_at,diff_at,scale_at,ht,hb]; omega
    · rw [move_at,ht]; omega
  · change x .reflection (Series.value z v [(t.a,d)]) (Series.value z v [(t.identity,1),(t.a.plus t.b,1)])
    simpa only [Series.value,identity_at,plus_at,ha,hb,Int.cast_one,zpow_zero,mul_one,add_zero] using hit

end Planar.Sieve.Calendar.Node
