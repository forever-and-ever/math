import Planar.Revolution
import Planar.Attack

/-! # Connecting the physical pulse reader to its symbolic certificate -/

namespace Planar.Sieve
open Mortality Compiler Tape Calendar

variable {t : Test} {n k a b : Nat} {v y d : Int} {third : Bool}

theorem Paid.room (run : Paid t n third (Z^k*v) y) (den : ¬P ∣ y) (first : ¬P ∣ v) :
    t.board.fee third<k := by
  have nz := wire_nonzero 0 1 (Z^k*v) den
  have safe := run.localAt ((Key.pay t.board third).nz nz)
  rw [Key.pay,Pipe.chain_act] at safe
  exact Pipe.delay_lt den (by decide : ¬P ∣ 1) first
    (t.board.load.back ((Pipe.drain _).nz nz) safe)

/-- A paid exit has the correct leading coefficient and block alignment. -/
def Test.Strict (t : Test) :=
  ∀ {n k : Nat} {v y d : Int} {third : Bool},
    Tone v d → Steady y → d≠0 → |d|<100 → Paid t n third (Z^k*v) y → d=1 ∧ k%9=1

theorem reader (strict : t.Strict) (n : Nat) : Follows Z (active t n) := by
  intro lane k d x y pk nz small low seen
  obtain ⟨l,eq⟩ := Int.eq_ofNat_of_zero_le pk.le
  subst k
  have pos : 0<l := by omega
  obtain ⟨i,j,size,e⟩ := low
  let u := d+Z*(i+Z*j)
  have main : x=u := by unfold u; rw [e]; push_cast; rfl
  have sig : Tone u d := ⟨i,j,size,rfl⟩
  have first := sig.first nz small
  obtain ⟨a,b,val,rfl,den,hit⟩ := seen
  have same : Z^l*u=a := by
    rw [main,zpow_natCast] at val
    exact_mod_cast val
  subst a
  rw [main]
  cases lane with
  | initial =>
    obtain ⟨hi,read⟩ := Reserved.seek (initial := true) (q := .c) (s := ink)
      hit den.unit (by decide) first pos
    have := hi rfl
    exact ⟨fun _ => by omega,on_bare pos sig den nz small read⟩
  | bare =>
    exact ⟨by simp [Band.reserved],on_bare pos sig den nz small (scan hit pos den.unit)⟩
  | armed =>
    obtain ⟨hi,read⟩ := Reserved.seek (initial := true) (q := cycleAt 0) (s := ink)
      hit den.unit (by decide) first pos
    have := hi rfl
    exact ⟨fun _ => by omega,by simpa only [zero_add] using on_cycle pos sig den nz small read⟩
  | scan m =>
    exact ⟨by simp [Band.reserved],
      on_cycle (p := m) pos sig den nz small (scan hit pos den.unit)⟩
  | echo =>
    obtain ⟨hi,read⟩ := Reserved.seek (initial := true) (q := .c) (s := H)
      hit den.unit (by decide) first pos
    have := hi rfl
    exact ⟨fun _ => by omega,on_echo sig den nz small read⟩
  | pay third =>
    have high := Paid.room (third := third) hit den.unit first
    have := t.board.margin third
    obtain ⟨one,phase⟩ := strict sig den nz small hit
    exact ⟨by simp [Band.reserved],one,by omega,by omega⟩

/-- Genuine raw powers and the one possible two-term exit. -/
theorem outcomes (strict : t.Strict) (big : 4<a) (ra : a%9=1) (rb : b%9=2)
    (high : 100<b) (hit : Entered t n .c ink (Z^a*(1+Z^b)) (1+Z^a*(1+Z^b))) :
    (a=5*b ∧ Paid t n false (Z^(b-1)) 1) ∨
    (2*b=3*a+1 ∧ (Paid t n false (Z^a) 1 ∨ Paid t n true (Z^(b-1)) 1 ∨
      Paid t n true (Z^a-Z^b) 1)) := by
  have one : Steady 1 := ⟨0,0,by decide,by ring⟩
  have base := one.from_height (1+Z^b) (by omega : 2≤a)
  have start := active_cast (lane := .initial) base hit
  have power : Z^a*(1+Z^b)=Z^a+Z^(a+b) := by rw [pow_add]; ring
  rw [power,Int.cast_add,Int.cast_add,Int.cast_add,Int.cast_one,Int.cast_pow Z a,Int.cast_pow Z (a+b)] at start
  have ready : active t n .initial ((Z : Rat)^(a : Int)+(Z : Rat)^((a : Int)+b))
      (1+((Z : Rat)^(a : Int)+(Z : Rat)^((a : Int)+b))) := by
    simpa only [← Int.natCast_add,zpow_natCast] using start
  have out := classify zz_ne (reader strict n) (by omega) (by omega) (by omega) (by omega) ready
  have dec : (b : Int)-1=((b-1 : Nat) : Int) := by omega
  rw [Landings,dec] at out
  simp only [zpow_natCast,← Int.cast_pow,← Int.cast_sub] at out
  rcases out with ⟨shape,done⟩|⟨shape,done|done|done⟩
  · exact .inl ⟨by omega,active_empty done⟩
  · exact .inr ⟨by omega,.inl (active_empty done)⟩
  · exact .inr ⟨by omega,.inr (.inl (active_empty done))⟩
  · exact .inr ⟨by omega,.inr (.inr (active_empty done))⟩

end Planar.Sieve
