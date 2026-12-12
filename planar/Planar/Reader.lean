import Planar.Revolution
import Planar.Attack

/-! # Connecting the physical pulse reader to its symbolic certificate -/

namespace Planar.Sieve
open Mortality Compiler Tape Calendar

variable {t : Test} {n k a b : Nat} {v y d : Int}

theorem Paid.room (run : Paid t n (Z^k*v) y) (den : ¬P ∣ y) (first : ¬P ∣ v) :
    t.board.fee<k := by
  have nz := ray_nonzero 1 (Z^k*v) den
  have safe := run.localAt ((Key.pay t.board).nz nz)
  rw [Key.pay,Pipe.chain_act] at safe
  exact Pipe.delay_lt den (by decide : ¬P ∣ 1) first
    (t.board.load.back ((Pipe.drain _).nz nz) safe)

/-- A paid exit has the correct leading coefficient and block alignment. -/
def Test.Strict (t : Test) :=
  ∀ {n k : Nat} {v y d : Int},
    Tone v d → Steady y → d≠0 → |d|<100 → Paid t n (Z^k*v) y → d=1 ∧ k%7=3

theorem reader (strict : t.Strict) (n : Nat) : Follows Z (active t n) := by
  intro lane k d x y pk nz small low seen
  obtain ⟨l,eq⟩ := Int.eq_ofNat_of_zero_le pk.le
  subst k
  have pos : 0<l := by omega
  obtain ⟨i,e⟩ := low
  let u := d+Z*i
  have main : x=u := by unfold u; rw [e]; push_cast; rfl
  have sig : Tone u d := ⟨i,by unfold u; ring⟩
  have first := sig.from_unit (small_unit nz small)
  obtain ⟨a,b,val,rfl,den,hit⟩ := seen
  have same : Z^l*u=a := by
    rw [main,zpow_natCast] at val
    exact_mod_cast val
  subst a
  rw [main]
  cases lane with
  | row q m fresh =>
    obtain ⟨hi,read⟩ := Reserved.seek (initial := fresh) (q := cycleAt q m)
      hit den.unit first pos
    exact ⟨fun x => by have := hi x; omega,on_cycle pos sig den nz small read⟩
  | pay =>
    have high := Paid.room hit den.unit first
    have := t.board.high
    have := t.board.large
    obtain ⟨one,phase⟩ := strict sig den nz small hit
    exact ⟨by simp [Band.reserved],one,by omega,by omega⟩

/-- Every accepting split produces a power at one of the two ratios. -/
theorem outcomes (strict : t.Strict) (big : 0<a) (ra : a%7=5) (rb : b%7=3)
    (high : 100<b) (hit : Entered t n ⟨false,0⟩ (Z^a) (1+Z^(a+b)+Z^a)) :
    (b=2*a ∨ 5*b=3*a) ∧ Paid t n (Z^b) 1 := by
  have base := Tone.one.from_height (1+Z^b) big
  rw [show 1+Z^(a+b)+Z^a=1+Z^a*(1+Z^b) by rw [pow_add]; ring] at hit
  have start := active_cast (lane := .row false 0 true) base hit
  rw [show Z^a*(1+Z^b)=Z^a+Z^(a+b) by rw [pow_add]; ring] at start
  have ready : active t n (.row false 0 true) ((Z : Rat)^(a : Int))
      (1+((Z : Rat)^(a : Int)+(Z : Rat)^((a : Int)+b))) := by
    simpa only [Int.cast_add,Int.cast_one,Int.cast_pow,← Int.natCast_add,zpow_natCast] using start
  obtain ⟨shape,land⟩ := classify zz_ne (reader strict n) (by omega) (by omega)
    (by omega) (by omega) ready
  rw [zpow_natCast,← Int.cast_pow] at land
  exact ⟨by omega,active_empty land⟩

end Planar.Sieve
