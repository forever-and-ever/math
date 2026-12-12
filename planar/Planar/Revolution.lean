import Planar.Plain

/-!
# The nine pulse positions

The first positive pulse can be reflected, and the second position
can cash a negative one. A split at position nine may reach a
negative pulse in any phase.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart Calendar

variable {t : Test} {n k f : Nat} {h : List Bool} {v b d : Int} {i : Fin 9}

/-- One-based pulse position on the cycle, with nine represented by zero. -/
def position (i : Fin 9) := ((i.val : Int)+1)%9

theorem cycle_after (i : Fin 9) : cycleAt (position i)=(q i).advance 1 := by
  rw [cycleAt,advance]
  exact congrArg q (Fin.ext (by dsimp [position]; omega))

private theorem lamp (i : Fin 9) : bright (position i)=(q i).bit := by
  have all : ∀ j : Fin 9, bright (position j)=(q j).bit := by decide
  exact all i

private theorem regular {bit : Bool} (den : Steady b) (nz : d≠0)
    (eq : (if (q i).bit then 1 else 0)+d=if bit then 1 else 0)
    (last : (q i).flag.bits <:+ h)
    (go : Hit t n (h++[bit]) ((Pipe.cut (dye bit)).act (crest (.q i) ink v b))) :
    onCycle Z (active t n) (position i) k d v b := by
  have flip : passes (position i) d := by
    rw [passes,lamp]
    split <;> rename_i light
    · have : d= -1 := by rw [if_pos light] at eq; split at eq <;> omega
      rw [this]; rfl
    · have : d=1 := by rw [if_neg light] at eq; split at eq <;> omega
      rw [this]; rfl
  have change : ink*v+dye (q i).bit*b=dye bit*b+ink*(v-d*b) := by
    have form (x : Bool) : dye x=ink*(if x then 1 else 0) := by cases x <;> simp [dye]
    rw [form,form]
    linear_combination ink*b*eq
  have here : Along t n ((q i).advance 1) ink (v-d*b) b :=
    Along.after last (by simp) (go.transfer (crest_pass change))
  rw [← cycle_after] at here
  exact .inl ⟨flip,_,_,by rw [Int.cast_sub,Int.cast_mul],rfl,den,here⟩

theorem cycle_pulse (sig : Tone v d) (den : Steady b) (nz : d≠0) (small : |d|<100)
    (last : (q i).flag.bits <:+ h) (go : Hit t n h (crest (.q i) ink v b)) :
    onCycle Z (active t n) (position i) k d v b := by
  have flags : ∀ j : Fin 9, ((q j).flag=.ray → j=0) ∧ ((q j).flag=.pair → j=1) ∧
      ((q j).flag=.split → j=8) ∧ (q j).flag≠.seal ∧ (q j).flag≠.zero := by decide
  obtain ⟨rayTag,pairTag,lastTag,noEnd,lit⟩ := flags i
  have turn := go.reading last (sig.sees den small)
  generalize hf : (q i).flag=u at turn
  cases turn with
  | bit bit eq run => exact regular den nz eq last run
  | endMark => contradiction
  | arm | triple => contradiction
  | fork eq =>
    obtain rfl := lastTag hf
    exact (nz (by simpa [Chart.bit] using eq)).elim
  | test eq fire =>
    obtain rfl := rayTag hf
    have e : d= -1 := by simpa [Chart.bit] using eq
    rw [e] at sig
    exact (fire.reject (by decide) den.unit (sig.sameMark den ink) (by decide)).elim
  | reflect eq fire =>
    obtain rfl := rayTag hf
    have e : d=1 := by simpa [Chart.bit] using eq
    subst d
    have low : Z ∣ v-b := by simpa using sig.relative den
    have steady : Steady (b-Z*(v-b)) := by
      refine den.shift ?_
      rw [sub_right_comm,sub_self,zero_sub,sq]
      exact dvd_neg.mpr (mul_dvd_mul_left _ low)
    refine .inr (.inl ⟨rfl,by decide,-(v-b),b-Z*(v-b),?_,?_,steady,
      fire.transfer (mirror_action _ _ _)⟩)
    · simp
    · simp
  | pair eq fire =>
    obtain rfl := pairTag hf
    have e : d= -1 := by simpa [Chart.bit] using eq
    subst d
    have steady : Steady (b-(v+b)) := by simpa using sig.sign
    refine .inr (.inr (.inl ⟨rfl,by decide,-(v+b),b-(v+b),?_,?_,steady,
      fire.transfer (pair_action _ _ _)⟩))
    · simp
    · push_cast; ring

theorem cycle_split (sig : Tone v d) (den : Steady b) (nz : d≠0) (small : |d|<100)
    (lt : f<k) (pos : 0<f) (split : Firing t n .split (crest (.q 8) ink (Z^f*v) b)) :
    onCycle Z (active t n) ((f : Int)%9) k d v b := by
  let D := b+Z^f*v
  have low : ¬P ∣ D := by
    intro bad
    exact den.unit ((dvd_add_left (dvd_mul_of_dvd_left (block_hit pos) _)).mp bad)
  have entry : Entered t n .r G (Z^f*v) D := split.transfer (split_action _ _ _)
  obtain ⟨big,turn⟩ := Reserved.seek (initial := true) entry low (by decide)
    (sig.first nz small) pos
  have high : 4<f := big rfl
  have base : Steady D := den.from_height v (by omega)
  rcases turn with ⟨l,endAt,_,more⟩|⟨_,_,_,bad,_⟩
  · obtain ⟨eq,test⟩ := follow_test sig base nz small endAt more
    subst d
    refine .inr (.inr (.inr ⟨rfl,f,by omega,by omega,rfl,?_⟩))
    have done := test.negative sig base
    simpa only [D,Int.cast_add,Int.cast_mul,Int.cast_pow,zpow_natCast] using done
  · contradiction

theorem on_cycle {p : Int} (pk : 0<k) (sig : Tone v d) (den : Steady b)
    (nz : d≠0) (small : |d|<100) (run : Arrive t n (cycleAt p) ink v b k) :
    onCycle Z (active t n) ((p+k)%9) k d v b := by
  rcases run with ⟨l,last,_,hit⟩|⟨f,lt,pos,slot,go⟩
  · let j : Fin 9 := ⟨((p%9).toNat+(k-1))%9,by omega⟩
    rw [show (p+k)%9=position j by unfold position j; dsimp; omega]
    exact cycle_pulse (i := j) sig den nz small last hit
  · have seq := congrArg Fin.val (Chart.q.inj slot)
    dsimp [cycleAt,advance] at seq
    rw [show (p+k)%9=(f : Int)%9 by omega]
    exact cycle_split sig den nz small lt pos go

end Planar.Sieve
