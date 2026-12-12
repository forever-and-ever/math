import Planar.March

/-!
# The arithmetic prefix and the two-letter beats

The only phase arrows not accounted for by the clock are the two
factor-six products. Neither can write the first bit.
-/

namespace Planar.Drum
open Mortality Sieve

variable {n s i c y b e f g j u v w z x : Nat} {r : Ratio}

private theorem extend (hs : s≤278) (gain : Gain c) (run : Sim n s x)
    (code : u ≡ c*card s [MOD 5^14]) (ink : g*u ≡ v [MOD width])
    (small : g≤3) (site : Site 0 v z) : Past n 0 v (g*(c*x)) := by
  have eq : v ≡ g*c*card s [MOD 5^14] := by
    rw [Nat.mul_assoc]
    exact (ink.symm.of_dvd (by decide)).trans (code.mul_left g)
  have child := site.entry rfl
  have low : v%125=g*c*card s%125 := eq.of_dvd (by decide)
  rw [Nat.mul_mod,card_low,show g*c%125=g*c from Nat.mod_eq_of_lt
    ((Nat.mul_le_mul small (by unfold Gain at gain; omega : c≤9)).trans_lt (by decide))] at low
  have accepted : Gain (g*c) := by
    have short : g*c≤3*9 := Nat.mul_le_mul small (by unfold Gain at gain; omega)
    rwa [show g*c=v%125 by omega]
  rw [← Nat.mul_assoc]
  exact .head hs accepted run eq

private theorem splitOff (hs : s≤278) (gain : Gain c) (run : Sim n s x)
    (code : u ≡ c*card s [MOD 5^14]) (bit : b≤1)
    (ink : 5*u+(2+b)*b ≡ (2+b)*v [MOD width]) (effect : 5*(c*x)=(2+b)*y) :
    Past n (beat 1) v y := by
  have lead : 5*u ≡ 5*(c*card s) [MOD 5^15] := code.mul_left' 5
  have head : Header s c b v :=
    (ink.symm.of_dvd (by decide : 5^15 ∣ width)).trans (lead.add_right _)
  exact .whole (by decide) (by decide)
    ⟨s,c,b,x,v,0,hs,gain,bit,run,head,effect.symm,by decide,by simp [Nat.ModEq]⟩

private theorem nextHead (hs : s≤278) (gain : Gain c) (run : Sim n s x)
    (code : u ≡ c*card s [MOD 5^14])
    (stroke : Stroke r 0 u (c*x) f v y) (site : Site f v z) : Past n f v y := by
  obtain ⟨rfl,ink,effect⟩ := stroke
  cases r with
  | half =>
    change 2*(c*x)=1*y at effect
    simp only [Ratio.num,Ratio.den,writeBy,add_zero,one_mul] at effect ink
    rw [← effect]
    exact extend hs gain run code (g := 2) ink (by decide) site
  | third =>
    change 3*(c*x)=1*y at effect
    simp only [Ratio.num,Ratio.den,writeBy,add_zero,one_mul] at effect ink
    rw [← effect]
    exact extend hs gain run code (g := 3) ink (by decide) site
  | two => exact splitOff hs gain run code (b := 0) (by decide) ink effect
  | three => exact splitOff hs gain run code (b := 1) le_rfl ink effect

private theorem nextWhole (lo : 1 ≤ i) (hi : i≤18)
    (prior : Sent n i u x) (valid : Live (beat i) u x)
    (stroke : Stroke r (beat i) u x f v y) (site : Site f v z) : Past n f v y := by
  obtain ⟨rfl,ink,eq⟩ := stroke
  have room := beat_lt hi
  rcases tick lo hi site.phase with rfl | rfl
  · simp only [Ratio.den,Ratio.num,writeBy,Nat.add_zero,one_mul] at eq ink
    rw [go,Nat.mod_eq_of_lt (by omega : 2*beat i<modulus),← eq]
    exact .half lo hi (b := 0) (by decide) prior valid ink.symm
  · simp only [Ratio.den,Ratio.num,writeBy,Nat.add_zero,one_mul] at eq ink
    rw [go,Nat.mod_eq_of_lt room,← eq]
    exact .half lo hi (b := 1) le_rfl prior valid ink.symm

/-- Completing either half of a neutral pair advances one beat. -/
theorem closeBeat (i : Nat) {a : Ratio} (kind : a=.two ∨ a=.three) :
    go a (a.num*beat i)=beat (i+1)%modulus := by
  refine (go_eq (Nat.mod_lt _ (by decide))).mpr ?_
  rw [advance]
  have rotate : 5*beat i+1 ≡ (5*beat i+1)%modulus [MOD modulus] :=
    (Nat.mod_mod _ _).symm
  refine Nat.ModEq.trans ?_ (rotate.mul_left _)
  rcases kind with rfl|rfl <;> simp only [Ratio.num,Ratio.den,advanceBy] <;> ring_nf <;> rfl

private theorem completed (lo : 1 ≤ i) (hi : i≤18) (prior : Sent n i u x)
    (valid : Live (beat i) u x) (bit : b≤1) (ink : v ≡ 5*u+b [MOD width])
    (site : Site (beat (i+1)%modulus) v z) : Past n (beat (i+1)%modulus) v (5*x) := by
  by_cases last : i=18
  · subst i
    change Site 0 v z at site
    exact prior.commit valid bit ink site
  · have room := beat_lt (i := i+1) (by omega)
    rw [Nat.mod_eq_of_lt (by omega : beat (i+1)<modulus)]
    exact .whole (by omega) (by omega) (prior.append lo bit ink)

private theorem nextHalf (lo : 1 ≤ i) (hi : i≤18) (bit : b≤1)
    (prior : Sent n i u x) (valid : Live (beat i) u x) (mid : w ≡ (2+b)*u [MOD width])
    (stroke : Stroke r ((2+b)*beat i) w ((2+b)*x) f v y)
    (site : Site f v z) : Past n f v y := by
  obtain ⟨rfl,ink,eq⟩ := stroke
  rcases tock lo hi bit site.phase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,bad⟩
  · rw [show go .two ((2+0)*beat i)=_ from closeBeat i (a := .two) (.inl rfl)] at site ⊢
    change 5*(2*x)=2*y at eq
    rw [show y=5*x by omega]
    refine completed lo hi prior valid (b := 0) (by decide) ?_ site
    change 5*w+0 ≡ 2*v [MOD width] at ink
    refine Nat.ModEq.cancel_left_of_coprime (c := 2) (by decide) (ink.symm.trans ?_)
    rw [add_zero,add_zero,Nat.mul_left_comm]
    exact mid.mul_left _
  · rw [show go .three ((2+1)*beat i)=_ from closeBeat i (a := .three) (.inr rfl)] at site ⊢
    change 5*(3*x)=3*y at eq
    rw [show y=5*x by omega]
    refine completed lo hi prior valid (b := 1) le_rfl ?_ site
    change 5*w+3 ≡ 3*v [MOD width] at ink
    refine Nat.ModEq.cancel_left_of_coprime (c := 3) (by decide) (ink.symm.trans ?_)
    rw [mul_add,mul_one,Nat.mul_left_comm 3]
    exact (mid.mul_left _).add_right _
  · obtain ⟨_,before,_⟩ := valid
    refine False.elim (escape (before.first rfl) (site.second ?_) ?_)
    · rcases bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    · rcases bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp only [Ratio.den,Ratio.num,writeBy,add_zero,one_mul] at ink
        rw [show 6*u=2*((2+1)*u) by ring]
        exact (mid.symm.mul_left _).trans ink
      · simp only [Ratio.den,Ratio.num,writeBy,add_zero,one_mul] at ink
        rw [show 6*u=3*((2+0)*u) by ring]
        exact (mid.symm.mul_left _).trans ink

theorem Past.next (prior : Past n e u x) (valid : Live e u x) (stroke : Stroke r e u x f v y)
    (site : Site f v z) : Past n f v y := by
  cases prior with
  | head bound gain run code => exact nextHead bound gain run code stroke site
  | whole lo hi sent => exact nextWhole lo hi sent valid stroke site
  | half lo hi bit sent start mid => exact nextHalf lo hi bit sent start mid stroke site

/-- A stroke can reach the distinguished residue only at a complete
data value, even if the physical address bypasses the slot test. -/
theorem Past.axis (prior : Past n e u x) (valid : Live e u x)
    (turn : go r e=0) (ink : r.den*u+writeBy r ≡ r.num*stop [MOD width]) :
    SourceMachine.U2Halts n := by
  have value : ∃ y, r.den*x=r.num*y := by
    have inside : go r e ∈ phases := by rw [turn]; exact (beat_mem (i := 0) (by decide)).1
    have whole (a : Ratio) (h : a=.half ∨ a=.third) (w : Nat) : ∃ v, a.den*w=a.num*v := by
      refine ⟨a.den*w,?_⟩
      rcases h with rfl|rfl <;> exact (one_mul _).symm
    cases prior with
    | head =>
      cases r with
      | half => exact whole _ (.inl rfl) _
      | third => exact whole _ (.inr rfl) _
      | two => exact False.elim ((by decide : go .two 0≠0) turn)
      | three => exact False.elim ((by decide : go .three 0≠0) turn)
    | whole lo hi _ => exact whole _ (tick lo hi inside) _
    | @half i b u x v lo hi bit _ _ _ =>
      rcases tock lo hi bit inside with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,bad⟩
      · exact ⟨5*x,Nat.mul_left_comm _ _ _⟩
      · exact ⟨5*x,Nat.mul_left_comm _ _ _⟩
      · exact whole _ (bad.imp And.left And.left) _
  obtain ⟨y,eq⟩ := value
  obtain ⟨_,site,_⟩ := ready 278 y stop_card
  exact (prior.next valid (show Stroke r e u x 0 stop y from ⟨turn,ink,eq⟩) site).finish .rfl

end Planar.Drum
