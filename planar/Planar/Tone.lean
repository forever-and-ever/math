import Planar.Scan
import Planar.Events

/-! # Integer representatives and the four compulsory blocks -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- An integer with known first digit in base Z. -/
def Tone (u d : Int) := Z ∣ u-d

/-- A denominator with constant digit one. -/
abbrev Steady (b : Int) := Tone b 1

namespace Tone
variable {u d b : Int}

theorem one : Steady 1 := by simp [Steady,Tone]

theorem from_unit (h : Tone u d) (one : ¬P ∣ d) : ¬P ∣ u :=
  fun q => one ((dvd_sub_right q).mp (block_low h))

theorem unit (h : Steady b) : ¬P ∣ b := h.from_unit (by decide)

theorem sign (h : Tone u (-1)) : Steady (-u) := by
  rw [Steady,Tone,show -u-1= -(u- -1) by ring]
  exact dvd_neg.mpr h

theorem relative (h : Tone u d) (s : Steady b) : Z ∣ u-d*b := by
  rw [show u-d*b=u-d-d*(b-1) by ring]
  exact dvd_sub h (dvd_mul_of_dvd_right s _)

theorem from_height {k : Nat} (s : Steady b) (u : Int) (lo : 0<k) :
    Steady (b+Z^k*u) := by
  rw [Steady,Tone,add_sub_right_comm]
  exact dvd_add s (dvd_mul_of_dvd_left (dvd_pow_self Z lo.ne') _)

end Tone

theorem small_unit {d : Int} (nz : d≠0) (small : |d|<100) : ¬ P ∣ d := by
  rintro ⟨l,e⟩
  have eq : d=51859*l := e
  have := abs_lt.mp small
  omega

theorem zz_ne : (Z : Rat)≠0 := by decide

variable {A B s u d : Int} {q : Chart} {t : Test} {n k : Nat}

theorem Z_delay (k : Nat) : Z^k=P^(11*k) := (pow_mul _ _ _).symm

theorem Pipe.drain_ray (k : Nat) (s u b : Int) :
    SameLine ((drain (11*k)).act (ray s (Z^k*u) b)) (ray s u b) := by
  have same (v : Int) : ray s v b=ray 1 (s*v) b := by rw [ray,ray,one_mul]
  rw [same,Z_delay,mul_left_comm,same]
  exact drain_act _ _ _

theorem Pipe.delay_lt {l : Nat} (base : ¬P ∣ B) (unit : ¬P ∣ s) (first : ¬P ∣ u)
    (live : LocalAt codingPrime ((drain (11*l)).act (ray s (Z^k*u) B))) : l<k := by
  have same : ray s (Z^k*u) B=ray 1 (P^(11*k)*(s*u)) B := by
    rw [ray,ray,one_mul,Z_delay,mul_left_comm]
  rw [same] at live
  have lt := drain_limit (by
    intro bad
    exact first ((codingPrime_isPrime.int_dvd_mul bad).resolve_left unit)) base live
  omega

theorem offset_act (q : Chart) (v b : Int) :
    SameLine ((Pipe.offset q).act (ray gain v b)) (signal q v b) := by
  rw [Pipe.offset,Pipe.chain_act,ray,Pipe.cut_act,Pipe.change_act,signal]
  exact scaled (s := 1) (by decide) (by ring) (by ring)

theorem entry_act (q : Chart) (v b : Int) :
    SameLine ((enterLane q).act (ray gain (Z^4*v) b)) (signal (q.advance 4) v b) :=
  Pipe.follow (Pipe.drain_ray 4 gain v b) (offset_act _ _ _)

/-- Continuation through an entry drain and a change of background. -/
def Entered (t : Test) (n : Nat) (q : Chart) (A B : Int) :=
  Hit t n [] ((enterLane q).act (ray gain A B))

/-- Continuation through a charge and a table lookup. -/
def Paid (t : Test) (n : Nat) (A B : Int) :=
  Hit t n [] ((Key.pay t.board).act (ray 1 A B))

theorem Entered.localDrain (h : Entered t n q A B) (unit : ¬P ∣ B) :
    LocalAt codingPrime ((Pipe.drain 44).act (ray gain A B)) := by
  have nz := ray_nonzero gain A unit
  have line := h.localAt ((enterLane q).nz nz)
  rw [enterLane,Pipe.chain_act] at line
  exact (Pipe.offset (q.advance 4)).back ((Pipe.drain 44).nz nz) line

theorem Entered.unwind (h : Entered t n q (Z^k*u) B) (base : ¬P ∣ B)
    (first : ¬P ∣ u) :
    4<k ∧ Along t n (q.advance 4) (Z^(k-4)*u) B := by
  have high : 4<k := Pipe.delay_lt base (by decide) first (l := 4) (h.localDrain base)
  have eq : Z^k*u=Z^4*(Z^(k-4)*u) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le high.le]
  rw [eq] at h
  exact ⟨high,.reset (h.transfer (entry_act q _ B))⟩

/-- Start at entry or resume on an already installed background. -/
def Reserved (t : Test) (n : Nat) (initial : Bool) (q : Chart) (A B : Int) :=
  if initial then Entered t n q A B else Along t n q A B

theorem Reserved.seek {initial : Bool} (h : Reserved t n initial q (Z^k*u) B)
    (base : ¬P ∣ B) (first : ¬P ∣ u) (pk : 0<k) :
    (initial → 4<k) ∧ Arrive t n q u B k := by
  cases initial with
  | false => exact ⟨by simp,scan h pk base⟩
  | true =>
    change Entered _ _ _ _ _ at h
    obtain ⟨big,run⟩ := h.unwind base first
    refine ⟨fun _ => big,?_⟩
    rcases scan run (by omega) base with ⟨l,tail,live⟩|⟨f,lt,pos,slot,next⟩
    · rw [Chart.add,show 4+(k-4-1)=k-1 by omega] at tail live
      exact .inl ⟨_,tail,live⟩
    · rw [Chart.add,show 4+(k-4-f-1)=k-f-1 by omega] at slot
      exact .inr ⟨_,by omega,pos,slot,next⟩

end Planar.Sieve
