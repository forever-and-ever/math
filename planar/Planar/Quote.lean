import Planar.Crossing

/-! # Guessing a split and starting the pulse train -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

/-- At synchronization the table leaves a geometric series. -/
def idle (n : Nat) := ray 1 (Z^n) (1-Z^n)

/-- After a legitimate split the numerator has two terms. -/
def pairSum (a b : Nat) := Z^a*(1+Z^b)

theorem pick_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .pick).act (idle n))
      (signal (.q 1) kick (Z^n*T) (T+L*Z^(n+board.delay))) := by
  rw [Key.command,Pipe.port,idle,ray,wire,Pipe.change_act,signal,wire,pow_add]
  exact scaled (s := 1) (by decide) (by ring) (by ring)

theorem quote_action (board : Board) (a b : Nat) :
    SameLine ((Key.split.fire board).act (crest (.q 8) kick (Z^a*T) (T+L*Z^(a+b))))
      ((enterLane r).act (ray amplitude (Z^a*T) (T+L*pairSum a b))) := by
  have start : crest (.q 8) kick (Z^a*T) (T+L*Z^(a+b))=
      crest (.q 8) ink (Z^a*L) (T+L*Z^(a+b)) := by
    unfold crest
    congr 1
    have eq : kick*T=ink*L := by decide
    linear_combination Z^a*eq
  rw [start]
  refine (split_action _ _ _).trans ((enterLane r).congruent ?_)
  rw [show T+L*Z^(a+b)+Z^a*L=T+L*pairSum a b by rw [pairSum,pow_add]; ring]
  rw [ray,wire,ray,wire]
  refine scaled (s := 1) (by decide) ?_ (by ring)
  have eq : G*L=amplitude*T := by decide
  linear_combination Z^a*eq

theorem start_action (board : Board) (v : Int) :
    SameLine ((Key.mirror.fire board).act (crest .r amplitude T (T+L*v)))
      ((enterLane c).act (ray ink v (1+v))) := by
  have cut : SameLine ((Pipe.cut Key.mirror.tag).act (crest .r amplitude T (T+L*v)))
      (ray amplitude (-(L*v)) (T+L*v)) := crest_cut (by rw [Key.tag,amplitude]; ring)
  refine Pipe.follow cut (Pipe.follow (g := enterLane c) ?_ (.refl _))
  change SameLine ((Pipe.port ink 0 (-H) (-Z) (by decide) (by decide)).act _)
    (ray ink v (1+v))
  rw [Pipe.port,ray,wire,Pipe.change_act,ray,wire]
  have gain : H*amplitude*L=ink^2*T := by decide
  have shear : Z*amplitude*L+ink*L=ink*T := by decide
  refine scaled (s := ink*T) (by decide) ?_ ?_
  · linear_combination v*gain
  · linear_combination (P*v)*shear

variable {t : Test} {k n a b : Nat} {h : List Bool}

theorem quote_unit (a b : Nat) (pa : 0<a) : ¬P ∣ T+L*pairSum a b := by
  have low : P ∣ L*pairSum a b := dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_left (block_hit pa) _) _
  rw [dvd_add_left low]
  decide

theorem pick_unit (n d : Nat) (pn : 0<n) : ¬P ∣ T+L*Z^(n+d) := by
  have low := dvd_mul_of_dvd_right (block_hit (show 0<n+d by omega)) L
  rw [dvd_add_left low]
  decide

private theorem early (ra : a%9=1) (rb : b%9=2) (code : Flag.ray.bits <:+ h)
    (run : Hit t k (h++[true]) ((Pipe.cut ink).act (crest .r amplitude T (T+L*pairSum a b)))) :
    False := by
  let A := -(amplitude*L*(1+Z^b))
  let B := ink*(T+L*pairSum a b)
  have cross : SameLine ((Pipe.cut ink).act (crest .r amplitude T (T+L*pairSum a b)))
      (signal (.q 1) ink (Z^a*A) B) := by
    rw [crest,Pipe.cut_act,signal,wire]
    refine (scaled (by decide : ink≠0) ?_ ?_).symm
    · unfold A B pairSum
      have shift : amplitude+r.tag=ink+P*(q 1).base := by decide
      linear_combination -(ink*(T+L*Z^a*(1+Z^b)))*shift
    · unfold B; ring
  have unit : ¬P ∣ B := fun bad => quote_unit a b (by omega)
    ((codingPrime_isPrime.int_dvd_mul bad).resolve_left (by decide))
  have low : Z ∣ ink*A+amplitude*B := by
    have delay : Z ∣ T-L := by decide
    rw [show ink*A+amplitude*B=ink*amplitude*((T-L)+L*(pairSum a b-Z^b)) by
      unfold A B; ring]
    refine dvd_mul_of_dvd_right (dvd_add delay (dvd_mul_of_dvd_right (dvd_sub ?_ ?_) _)) _
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : a≠0)) _
    · exact dvd_pow_self _ (by omega : b≠0)
  exact no_cross ra unit low ⟨_,Flag.Ready.next code (by decide),by simp,run.transfer cross⟩

theorem launched (ra : a%9=1) (rb : b%9=2)
    (run : Firing t k .split (crest (.q 8) kick (Z^a*T) (T+L*Z^(a+b)))) :
    4<a ∧ Entered t k .c ink (pairSum a b) (1+pairSum a b) := by
  have pos : 0<a := by omega
  have entry : Entered t k .r amplitude (Z^a*T) (T+L*pairSum a b) :=
    run.transfer (quote_action _ a b)
  have base := quote_unit a b pos
  obtain ⟨big,scan⟩ := Reserved.seek (initial := true) entry base (by decide) (by decide) pos
  refine ⟨big rfl,?_⟩
  rcases scan with ⟨l,last,_,hit⟩|⟨_,_,_,bad,_⟩
  · have low : P ∣ amplitude*T-ink*1*(T+L*pairSum a b) := by
      rw [show amplitude*T-ink*1*(T+L*pairSum a b)=
        (amplitude-ink)*T-ink*L*pairSum a b by ring]
      exact dvd_sub (dvd_mul_of_dvd_left (by decide) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (block_hit pos) _) _)
    have seen : Reads (crest .r amplitude T (T+L*pairSum a b)) 1 := by
      simpa [Chart.bit] using crest_head (q := .r) base low (by decide) (by decide)
    have read : Reading t k l (crest .r amplitude T (T+L*pairSum a b)) 1 .ray :=
      hit.reading last seen
    cases read with
    | test neg => contradiction
    | reflect _ fire => exact fire.transfer (start_action t.board _)
    | bit bit eq go =>
      obtain rfl : bit=true := by cases bit <;> first | rfl | contradiction
      exact (early ra rb last go).elim
  · contradiction

end Planar.Sieve
