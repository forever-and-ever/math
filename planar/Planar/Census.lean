import Planar.Children

/-!
# Soundness of the pulse certificate

The invariant is existential: a successful run either has one of
the two listed outcomes, or realizes some node still on the stack.
Only closing an exact symbolic expression can discharge a live node.
-/

namespace Planar.Sieve.Calendar.Node
open Form Region

variable {z a b d : Int} {x : Live} {t : Node} {v : List Int} {k : Form}

theorem identity_at (t : Node) (v : List Int) : t.identity.atV v=0 := by
  rw [identity,scale_at,zero_mul]

private theorem Fits.close (h : t.Fits z x a b v) {e : Bool}
    (ok : t.matchesEnd) (eq : (t.claim e).atV v=0) : Landings z x a b := by
  obtain ⟨⟨side,line⟩,den⟩ : (t.lane=.pay ∧ t.num=[(t.b,1)]) ∧ t.den=[(t.identity,1)] := by
    simpa [matchesEnd] using ok
  have good := h.hit
  refine ⟨?_,by simpa [side,line,den,Series.value,identity_at,h.right] using good⟩
  cases e <;> simp only [claim,Bool.false_eq_true,if_false,if_true,diff_at,scale_at,h.left,h.right]
    at eq <;> omega

private theorem Fits.expose (hz : (z : Rat)≠0) (law : Follows z x)
    (h : t.Fits z x a b v) {p w} (ok : t.front k d p w) :
    Pending z x a b (t.children k d) := by
  simp only [front,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨pos,nz⟩,small⟩,first⟩,rest⟩ := ok
  have len := cert h.holds pos
  rw [move_at] at len
  have live := h.hit
  rw [Series.align_at z v t.num hz k] at live
  obtain ⟨i,e⟩ := Series.isolate (z := z) h.holds rest
  rw [first] at e
  exact h.next hz (law _ _ _ _ _ (by omega) nz small ⟨i,e⟩ live)

theorem Fits.advance (hz : (z : Rat)≠0) (law : Follows z x)
    (h : t.Fits z x a b v) {r : Ticket} {ts : List Node}
    (check : t.step r=some ts) : Landings z x a b ∨ Pending z x a b ts := by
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
      refine .inr ⟨_,List.mem_cons_self,v,h.holds,h.left,h.right,?_⟩
      simpa only [rename,Series.fuse_at z v _ eq] using h.hit
    · contradiction
  | pulse k d p w =>
    rw [step] at check
    split at check
    · rename_i ok
      obtain rfl := Option.some.inj check
      exact .inr (h.expose hz law ok)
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

theorem discharge (hz : (z : Rat)≠0) (law : Follows z x) {ts : List Node}
    (live : Pending z x a b ts) {script : List Ticket} (ok : replay script ts=some []) :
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
        obtain ⟨y,mem,v,fit⟩ := live
        rcases List.mem_cons.mp mem with rfl|old
        · rcases fit.advance hz law row with hit|⟨i,inList,occurs⟩
          · exact hit
          · exact ih ⟨i,List.mem_append_left _ inList,occurs⟩ ok
        · exact ih ⟨y,List.mem_append_right _ old,v,fit⟩ ok

theorem start (pa : 0<a) (ha : a%7=5) (hb : b%7=3) (big : 100<b)
    (hit : x (.row false 0 true) ((z : Rat)^a) (1+((z : Rat)^a+(z : Rat)^(a+b)))) :
    Pending z x a b [root] := by
  let v := [a/7,b/7]
  have ha' : root.a.atV v=a := by
    change (5 : Int)+7*(1*(a/7)+(0*(b/7)+0))=a
    omega
  have hb' : root.b.atV v=b := by
    change (3 : Int)+7*(0*(a/7)+(1*(b/7)+0))=b
    omega
  refine ⟨_,List.mem_cons_self,v,?_,ha',hb',?_⟩
  · change Holds [root.a.move (-1),root.b.move (-101)] v
    simp only [Holds,List.mem_cons,List.not_mem_nil,or_false]
    rintro y (rfl|rfl)
    · rw [move_at,ha']; omega
    · rw [move_at,hb']; omega
  · let A := [(root.a,(1 : Int)),(root.a.plus root.b,1)]
    change x (.row false 0 true) (Series.value z v [(root.a,1)]) (Series.value z v ((root.identity,1)::A))
    simpa only [A,Series.value,identity_at,plus_at,ha',hb',Int.cast_one,zpow_zero,mul_one,
      add_zero] using hit

end Planar.Sieve.Calendar.Node
