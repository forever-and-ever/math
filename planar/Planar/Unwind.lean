import Planar.Arcs

/-!
# Recovering a run from arbitrary letters

The finite phase graph forces every beat. At the last beat the order
VHU would write 15 at entry, an excluded suffix. Thus a return is by
UV and has already passed the instruction check.
-/

namespace Planar.Drum
open Mortality Sieve

variable {n s i c y b e f g j u v w x z : Nat} {r : Ratio}

private theorem beginWord (bound : s≤1023) (gain : Gain c) (run : Sim n s y)
    (cardinal : 6*u ≡ c*card s [MOD 5^22]) (bit : b≤1)
    (ink : 5*u+(2+b)*b ≡ (2+b)*v [MOD width]) (bill : 5*(c*y)=(2+b)*z) :
    Past n (beat 0) v z := by
  refine .whole (by decide) ⟨s,c,b,y,v,0,bound,gain,bit,run,header_cut cardinal ink,
    ?_,by decide,?_⟩
  · simpa using bill.symm
  · simp only [pow_zero,one_mul,add_zero]; exact .rfl

private theorem extend (bound : s≤1023) (gain : Gain c) (run : Sim n s y)
    (cardinal : 6*u ≡ c*card s [MOD 5^22])
    (stroke : Stroke r 0 u (c*y) f v z) (site : Site f v j) : Past n f v z := by
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | six =>
    simp only [Ratio.den,writeBy,add_zero,Ratio.num,one_mul] at ink effect
    have next := next_entry cardinal ink
    have valid := head_allowed gain next (site.entry rfl)
    rw [← effect,← mul_assoc]
    exact .head bound valid run next
  | two => exact beginWord bound gain run cardinal (b := 0) (by decide) ink effect
  | three => exact beginWord bound gain run cardinal (b := 1) (by decide) ink effect

private theorem after_first_u (hi : i≤17) (prior : Sent n i u y) (valid : Live (beat i) u y)
    (code : 5*u ≡ 2*w [MOD width]) (bill : 5*y=2*x)
    (stroke : Stroke r (afterU i) w x f v z) (site : Site f v j) : Past n f v z := by
  obtain ⟨_,badH,badU,_⟩ := diagram hi
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | six => exact (badH site.phase).elim
  | two => exact (badU site.phase).elim
  | three =>
    have out := uv_ink code ink
    have cost : 25*y=6*z := by
      change 5*x=3*z at effect
      omega
    change Past n (afterUV i) v z
    rcases lt_or_eq_of_le hi with more|done
    · exact .left more prior out cost
    · subst i
      obtain ⟨a,k,bound,size,run,written⟩ := prior.result valid
      rw [last,show z=25*k by omega]
      exact Past.start bound run (((Nat.ModEq.symm out).of_dvd (by decide : 5^22 ∣ width)).trans written)

private theorem after_first_v (hi : i≤17) (prior : Sent n i u y)
    (code : 5*u+3 ≡ 3*w [MOD width]) (bill : 5*y=3*x)
    (stroke : Stroke r (afterV i) w x f v z) (site : Site f v j) : Past n f v z := by
  obtain ⟨_,_,_,badU,badV,_⟩ := diagram hi
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | two => exact (badU site.phase).elim
  | three => exact (badV site.phase).elim
  | six =>
    simp only [Ratio.den,Ratio.num,writeBy,add_zero,one_mul] at ink effect
    rw [show z=10*y by omega]
    exact .right hi prior (vh_ink code ink)

private theorem end_zero (hi : i<17) (prior : Sent n i u y)
    (code : 25*u+6 ≡ 6*w [MOD width]) (bill : 25*y=6*x)
    (stroke : Stroke r (afterUV i) w x f v z) (site : Site f v j) : Past n f v z := by
  obtain ⟨_,_,_,_,_,_,_,_,finish,_⟩ := diagram hi.le
  obtain ⟨badU,badV,done⟩ := finish hi
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | two => exact (badU site.phase).elim
  | three => exact (badV site.phase).elim
  | six =>
    simp only [Ratio.den,Ratio.num,writeBy,add_zero,one_mul] at ink effect
    rw [done,show z=25*y by omega]
    exact .whole (by omega) (prior.append (j := 0) (by decide) (code.trans ink))

private theorem end_one (hi : i≤17) (prior : Sent n i u y)
    (code : 10*u+6 ≡ w [MOD width])
    (stroke : Stroke r (afterVH i) w (10*y) f v z) (site : Site f v j) : Past n f v z := by
  obtain ⟨_,_,_,_,_,badH,badV,finish,_⟩ := diagram hi
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | six => exact (badH site.phase).elim
  | three => exact (badV site.phase).elim
  | two =>
    have out := finish_one code ink
    change 5*(10*y)=2*z at effect
    by_cases done : i=17
    · rw [if_pos done] at finish
      exact False.elim (full_last out (site.entry finish))
    · rw [if_neg done] at finish
      rw [finish,show z=25*y by omega]
      exact .whole (by omega) (prior.append (j := 1) (by decide) out)

theorem Past.next (prior : Past n e u x) (valid : Live e u x) (stroke : Stroke r e u x f v y)
    (site : Site f v j) : Past n f v y := by
  cases prior with
  | head bound gain run card => exact extend bound gain run card stroke site
  | whole hi prior =>
    obtain ⟨rfl,ink,effect⟩ := stroke
    cases r with
    | six => exact ((diagram hi).1 site.phase).elim
    | two => exact .firstU hi prior valid ink effect
    | three => exact .firstV hi prior ink effect
  | firstU hi prior ok ink bill => exact after_first_u hi prior ok ink bill stroke site
  | firstV hi prior ink bill => exact after_first_v hi prior ink bill stroke site
  | left hi prior ink bill => exact end_zero hi prior ink bill stroke site
  | right hi prior ink => exact end_one hi prior ink stroke site

/-- At the first multiple of the descent period there might be no slot
prime. The last data division is nevertheless integral. -/
theorem Past.axis (prior : Past n e u x) (valid : Live e u x)
    (turn : go r e=0) (ink : r.den*u+writeBy r ≡ r.num*stop [MOD width]) :
    SourceMachine.U2Halts n := by
  have value : ∃ y, r.den*x=r.num*y := by
    cases r with
    | six => exact ⟨6*x,(one_mul _).symm⟩
    | two =>
      have exclude : ∀ k : Fin 18, go .two (beat k.val)≠0 ∧ go .two (afterU k.val)≠0 ∧
          go .two (afterV k.val)≠0 ∧ go .two (afterUV k.val)≠0 := by decide
      cases prior with
      | head => exact ((by decide : go .two 0≠0) turn).elim
      | whole hi _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).1 turn).elim
      | firstU hi _ _ _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).2.1 turn).elim
      | firstV hi _ _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).2.2.1 turn).elim
      | left hi _ _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi.le⟩).2.2.2 turn).elim
      | @right _ _ y _ _ _ _ => exact ⟨25*y,by change 5*(10*y)=2*(25*y); omega⟩
    | three =>
      have exclude : ∀ k : Fin 18, go .three (beat k.val)≠0 ∧
          go .three (afterV k.val)≠0 ∧ go .three (afterUV k.val)≠0 ∧
          go .three (afterVH k.val)≠0 ∧ (go .three (afterU k.val)=0 → k.val=17) := by decide
      cases prior with
      | head => exact ((by decide : go .three 0≠0) turn).elim
      | whole hi _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).1 turn).elim
      | firstV hi _ _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).2.1 turn).elim
      | left hi _ _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi.le⟩).2.2.1 turn).elim
      | right hi _ _ => exact ((exclude ⟨_,Nat.lt_succ_of_le hi⟩).2.2.2.1 turn).elim
      | @firstU i _ _ _ _ hi sent ok _ bill =>
        have eq : i=17 := (exclude ⟨_,Nat.lt_succ_of_le hi⟩).2.2.2.2 turn
        subst i
        obtain ⟨_,w,_,size,_⟩ := sent.result ok
        exact ⟨25*w,by change 5*x=3*(25*w); omega⟩
  obtain ⟨y,eq⟩ := value
  obtain ⟨_,site,_⟩ := ready 790 y stop_card
  exact (prior.next valid (show Stroke r e u x 0 stop y from ⟨turn,ink,eq⟩) site).finish .rfl

end Planar.Drum
