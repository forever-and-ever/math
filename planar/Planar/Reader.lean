import Planar.Revolution
import Planar.Attack

/-! # Connecting the physical pulse reader to its symbolic certificate -/

namespace Planar.Sieve
open Mortality Compiler Tape Calendar
open Planar.Shuttle (Drop)

variable {t : Test} {n k a b : Nat} {v y d : Int} {r : Ribbon}

private theorem pay_event (load : t.board.load=r.load) (den : Steady y)
    (first : ¬P ∣ v) (hit : Paid t n (Z^k*v) y) :
    event Z (active t n) .pay k d v y := by
  have high := hit.room den.unit first
  let j := k-3*t.board.fee-1
  have len : k=3*t.board.fee+(j+1) := by unfold j; omega
  have eq : Z^k*v=Z^(3*t.board.fee)*(Z*(Z^j*v)) := by
    rw [len,pow_add,pow_succ',mul_assoc,mul_assoc]
  rw [eq] at hit
  have start := Ribbon.begin load (hit.transfer (pay_action t _ _))
  have steady : Steady (y-Z^(2*t.board.fee)*(Z*(Z^j*v))) := by
    rw [sub_eq_add_neg,← mul_neg]
    exact den.from_height _ (by have := t.board.high; have := t.board.large; omega)
  refine ⟨by simp [Band.reserved],(t.board.fee : Int),?_,by omega,?_,
    Z*(Z^j*v),_,?_,?_,steady,r,2*t.board.fee,_,?_,rfl,start⟩
  · have := t.board.high; have := t.board.large; omega
  · have := t.board.shift; omega
  · rw [show (k : Int)-3*t.board.fee=((j+1 : Nat) : Int) by omega,zpow_natCast,
      pow_succ',mul_assoc,Int.cast_mul,Int.cast_mul,Int.cast_pow Z j]
  · rw [show (k : Int)-t.board.fee=((2*t.board.fee+(j+1) : Nat) : Int) by omega,zpow_natCast,
      pow_add,pow_succ',mul_assoc,mul_assoc,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,
      Int.cast_pow Z (2*t.board.fee),Int.cast_pow Z j]
  · have := t.board.shift; omega

private theorem table_event {phase : Int} (big : 0<k) (den : Steady y)
    (sig : Tone v d) (nz : d≠0) (small : |d|<100)
    (hit : Physical t n (.table phase) (Z^k*v) y) :
    event Z (active t n) (.table phase) k d v y := by
  obtain ⟨r,i,a,clock,eq,walk⟩ := hit
  obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1,by omega⟩
  rw [pow_succ',mul_assoc] at eq
  obtain rfl := mul_left_cancel₀ (by decide : Z≠0) eq
  have pulse := walk.skip den.unit
  obtain ⟨u,low⟩ := sig.relative den
  have read : v=d*y+Z*u := by omega
  obtain ⟨one,cell⟩ := pulse.test den.unit read nz small
  refine ⟨by simp [Band.reserved],one,?_⟩
  intro off
  have free : r.cell (i+l)=.free := by
    have no : r.cell (i+l)≠.endMark := by
      intro wrong
      have := r.aligned.trans ((r.delimiter _).mp wrong)
      omega
    cases e : r.cell (i+l) <;> first | rfl | contradiction
  refine ⟨v-y,y,by rw [Int.cast_sub],rfl,den,r,i+l+1,u,by omega,?_,
    pulse.advance den.unit read (.inr ⟨one,free⟩)⟩
  rw [one,one_mul] at read
  omega

theorem reader (load : t.board.load=r.load) (n : Nat) : Follows Z (active t n) := by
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
  | pay => exact pay_event load den first hit
  | table _ => exact table_event pos den sig nz small hit

/-- A successful split must give a pure power with a certified exponent. -/
theorem outcomes (load : t.board.load=r.load) (big : 0<a) (rb : b%7=2)
    (high : 100≤b) (hit : Entered t n ⟨false,0⟩ (Z^a) (1+Z^(a+b)+Z^a)) :
    ∃ m, Drop (a+b) m ∧ Paid t n (Z^m) 1 := by
  have base := Tone.one.from_height (1+Z^b) big
  rw [show 1+Z^(a+b)+Z^a=1+Z^a*(1+Z^b) by rw [pow_add]; ring] at hit
  have start := active_cast (lane := .row false 0 true) base hit
  rw [show Z^a*(1+Z^b)=Z^a+Z^(a+b) by rw [pow_add]; ring] at start
  have ready : active t n (.row false 0 true) ((Z : Rat)^(a : Int))
      (1+((Z : Rat)^(a : Int)+(Z : Rat)^((a : Int)+b))) := by
    simpa only [Int.cast_add,Int.cast_one,Int.cast_pow,← Int.natCast_add,zpow_natCast] using start
  obtain ⟨j,pos,shape,land⟩ := classify zz_ne (reader load n) (by omega) (by omega) (by omega) ready
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le pos.le
  rw [zpow_natCast,← Int.cast_pow] at land
  exact ⟨l,by simpa only [← Int.natCast_add,Int.toNat_natCast] using shape,active_empty land⟩

end Planar.Sieve
