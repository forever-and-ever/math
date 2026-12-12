import Planar.Scan
import Planar.Events

/-! # Integer representatives and the four compulsory blocks -/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- One controlled coefficient beyond the lead. -/
def Tone (u d : Int) := ∃ i j : Int, |i|≤400 ∧ u=d+Z*(i+Z*j)

/-- A controlled denominator with constant digit one. -/
abbrev Steady (b : Int) := Tone b 1

namespace Tone

variable {u d b : Int}

theorem low (h : Tone u d) : Z ∣ u-d := by
  obtain ⟨i,j,_,rfl⟩ := h
  exact ⟨i+Z*j,by ring⟩

theorem small (h : Tone u d) : P ∣ u-d := block_low h.low

theorem from_unit (h : Tone u d) (one : ¬P ∣ d) : ¬ P ∣ u :=
  fun q => one ((dvd_sub_right q).mp h.small)

theorem unit (h : Steady b) : ¬ P ∣ b := h.from_unit (by decide)

theorem shift (h : Tone u d) {t : Int} (diff : Z^2 ∣ t-u) : Tone t d := by
  obtain ⟨i,j,lo,rfl⟩ := h
  obtain ⟨m,e⟩ := diff
  exact ⟨i,j+m,lo,by linear_combination e⟩

theorem sign (h : Tone u (-1)) : Steady (-u) := by
  obtain ⟨i,j,lo,rfl⟩ := h
  exact ⟨-i,-j,by rwa [abs_neg],by ring⟩

theorem relative (h : Tone u d) (s : Steady b) : Z ∣ u-d*b := by
  rw [show u-d*b=u-d-d*(b-1) by ring]
  exact dvd_sub h.low (dvd_mul_of_dvd_right s.low _)

theorem from_height {k : Nat} (s : Steady b) (u : Int) (lo : 2≤k) :
    Steady (b+Z^k*u) := by
  refine s.shift ?_
  rw [add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (pow_dvd_pow Z lo) _

end Tone

theorem small_unit {d : Int} (nz : d≠0) (small : |d|<2000) : ¬ P ∣ d := by
  rintro ⟨l,e⟩
  have eq : d=51859*l := e
  have := abs_lt.mp small
  omega

theorem zz_ne : (Z : Rat)≠0 := by decide

variable {A B s u d : Int} {q : Chart} {t : Test} {n k : Nat}

theorem Z_delay (k : Nat) : Z^k=P^(7*k) := (pow_mul _ _ _).symm

theorem Pipe.drain_ray (k : Nat) (s u b : Int) :
    SameLine ((drain (7*k)).act (ray s (Z^k*u) b)) (ray s u b) := by
  have same (v : Int) : ray s v b=ray 1 (s*v) b := by rw [ray,wire,ray,wire,one_mul]
  rw [same,Z_delay,mul_left_comm,same]
  exact drain_act _ _ _

theorem Pipe.delay_lt {l : Nat} (base : ¬P ∣ B) (unit : ¬P ∣ s) (first : ¬P ∣ u)
    (live : LocalAt codingPrime ((drain (7*l)).act (ray s (Z^k*u) B))) : l<k := by
  have same : ray s (Z^k*u) B=ray 1 (P^(7*k)*(s*u)) B := by
    rw [ray,wire,ray,wire,one_mul,Z_delay,mul_left_comm]
  rw [same] at live
  have lt := drain_limit (by
    intro bad
    exact first ((codingPrime_isPrime.int_dvd_mul bad).resolve_left unit)) base live
  omega

theorem entry_act (q : Chart) (s v b : Int) :
    SameLine ((enterLane q).act (ray s (Z^4*v) b)) (signal (q.advance 4) s v b) := by
  refine Pipe.follow (Pipe.drain_ray 4 s v b) ?_
  rw [Pipe.offset,ray,wire,Pipe.change_act,signal,wire]
  refine scaled (s := 1) (by decide) (by ring) (by ring)

/-- Continuation through an entry drain and a change of background. -/
def Entered (t : Test) (n : Nat) (q : Chart) (s A B : Int) :=
  Hit t n [] ((enterLane q).act (ray s A B))

/-- Continuation through a charge and a table lookup. -/
def Paid (t : Test) (n : Nat) (third : Bool) (A B : Int) :=
  Hit t n [] ((Key.pay t.board third).act (ray 1 A B))

theorem Entered.localDrain (h : Entered t n q s A B) (unit : ¬P ∣ B) :
    LocalAt codingPrime ((Pipe.drain 28).act (ray s A B)) := by
  have nz := wire_nonzero 0 s A unit
  have line := h.localAt ((enterLane q).nz nz)
  rw [enterLane,Pipe.chain_act] at line
  exact (Pipe.offset (q.advance 4)).back ((Pipe.drain 28).nz nz) line

theorem Entered.unwind (h : Entered t n q s (Z^k*u) B) (base : ¬P ∣ B) (gain : ¬P ∣ s)
    (first : ¬P ∣ u) :
    4<k ∧ Along t n (q.advance 4) s (Z^(k-4)*u) B := by
  have high : 4<k := Pipe.delay_lt base gain first (l := 4) (h.localDrain base)
  have eq : Z^k*u=Z^4*(Z^(k-4)*u) := by
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le high.le]
  rw [eq] at h
  exact ⟨high,.reset (h.transfer (entry_act q s _ B))⟩

/-- Start at entry or resume on an already installed background. -/
def Reserved (t : Test) (n : Nat) (initial : Bool) (q : Chart) (s A B : Int) :=
  if initial then Entered t n q s A B else Along t n q s A B

/-- Either the next pulse is reached or a split interrupts the scan. -/
def Arrive (t : Test) (n : Nat) (q : Chart) (s u B : Int) (k : Nat) :=
  (∃ l, (q.advance (k-1)).flag.bits <:+ l ∧
    (q=.c → k=1 → ¬Key.arm.pre <:+ l) ∧ Hit t n l (crest (q.advance (k-1)) s u B)) ∨
  ∃ f, f<k ∧ 0<f ∧ q.advance (k-f-1)=.q 8 ∧
    Firing t n .split (crest (.q 8) s (Z^f*u) B)

theorem Reserved.seek {initial : Bool} (h : Reserved t n initial q s (Z^k*u) B)
    (base : ¬P ∣ B) (gain : ¬P ∣ s) (first : ¬P ∣ u) (pk : 0<k) :
    (initial → 4<k) ∧ Arrive t n q s u B k := by
  cases initial with
  | false => exact ⟨by simp,scan h pk base⟩
  | true =>
    change Entered _ _ _ _ _ _ at h
    obtain ⟨big,run⟩ := h.unwind base gain first
    refine ⟨fun _ => big,?_⟩
    rcases scan run (by omega) base with ⟨l,tail,_,live⟩|⟨f,lt,pos,slot,next⟩
    · rw [Chart.add,show 4+(k-4-1)=k-1 by omega] at tail live
      exact .inl ⟨_,tail,fun _ eq => by omega,live⟩
    · rw [Chart.add,show 4+(k-4-f-1)=k-f-1 by omega] at slot
      exact .inr ⟨_,by omega,pos,slot,next⟩

end Planar.Sieve
