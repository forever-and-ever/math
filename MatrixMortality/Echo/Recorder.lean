import MatrixMortality.Echo.Period
import MatrixMortality.Echo.Digits
import MatrixMortality.Echo.Overtone

/-!
# Streams of program and data

The program repeats forever. The finite queue is superimposed on it as
two pulses per mark. Either contribution can be read one digit at a time.
-/

namespace MatrixMortality.Echo.Beacon

open Scale RationalBlock

variable (p : Beacon) (s : Scale)

/-- One complete clock period. -/
def periodSize := p.period*p.b

theorem b_pos : 0<p.b := by have := p.wide; omega

theorem period_pos : 0<p.periodSize := Nat.mul_pos p.pos p.b_pos

/-- The baseline word, rotated to the current block. -/
def drum (j : ℕ) : s.Stream := s.periodic p.program p.periodSize p.period_pos p.cycle (j*p.b)

/-- Rational value of the baseline at the beginning of cell j. -/
def readout (j : ℕ) := (p.drum s j).val 0

theorem drum_small (j : ℕ) : (p.drum s j).Bound p.b := by
  intro i
  change |(p.program (j*p.b+i) : ℤ)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (p.limits _).1

theorem drum_rotate (j : ℕ) :
    p.readout s j = value s.r (p.clock j false)+s.r^p.b*p.readout s (j+1) := by
  have eq := (p.drum s j).take 0 (p.clock j false) (fun t lt => by
    rw [clock_length] at lt
    simp only [drum,periodic,zero_add,p.slice j lt])
  rw [clock_length,zero_add] at eq
  have endAt : (p.drum s j).val p.b=p.readout s (j+1) := by
    simp [readout,drum,periodic,add_mul]
  rw [endAt] at eq
  exact eq

theorem drum_reset {j : ℕ} (sync : j%p.period=0) :
    p.readout s j=p.readout s 0 := by
  have cycle (k : ℕ) : p.program (j*p.b+k)=p.program k := by
    obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero sync
    rw [mul_right_comm,add_comm]
    clear sync
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,← add_assoc,cycle,ih]
  have shift (n k : ℕ) :
      s.window p.program (j*p.b+k) n=s.window p.program k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [window,window,cycle,add_assoc,ih]
  simp only [readout,drum,periodic,shift,zero_mul,zero_add]

private def bitStream (x : Bool) : s.Stream :=
  (((Stream.one s).delay p.h).add ((Stream.one s).delay (p.h+1))).times (p.b*x.toNat)

private theorem bit_value (x : Bool) : (p.bitStream s x).val 0=p.marks s.r [x] := by
  simp only [bitStream,Stream.times,Stream.add,Stream.delay_zero,Stream.one,Stream.finite,
    List.drop_zero,marks,List.map_cons,List.map_nil,value,weight]
  push_cast
  ring

private theorem bit_digit (x : Bool) (i : ℕ) :
    (p.bitStream s x).digit i = p.bump x i := by
  simp only [bitStream,Stream.times,Stream.add,Stream.delay,Stream.single,bump]
  rcases lt_trichotomy i p.h with low|rfl|high
  · simp [low,show i<p.h+1 by omega,low.ne,show i≠p.h+1 by omega]
  · simp
  · have hi : ¬i<p.h := by omega
    have top : ¬i<p.h+1 := by omega
    have ne : i-p.h≠0 := by omega
    rw [if_neg hi,if_neg top,if_neg ne]
    by_cases pos : i=p.h+1
    · simp [pos]
    · simp [show i-(p.h+1)≠0 by omega,high.ne',pos]

/-- The finite stream of data marks. -/
def data : List Bool → s.Stream
  | [] => Stream.finite s []
  | x::w => (p.bitStream s x).add ((data w).delay p.b)

theorem data_value (w : List Bool) : (p.data s w).val 0=p.marks s.r w := by
  induction w with
  | nil => simp [data,Stream.finite,marks,value]
  | cons x w ih =>
    rw [data, Stream.add,← List.singleton_append,marks_append]
    simp [Stream.delay_zero,bit_value,ih]

theorem data_head (x : Bool) (w : List Bool) {i : ℕ} (early : i<p.b) :
    (p.data s (x::w)).digit i=p.bump x i := by
  simp only [data,Stream.add,Stream.delay,bit_digit,if_pos early,add_zero]

theorem data_tail (x : Bool) (w : List Bool) (i : ℕ) :
    (p.data s (x::w)).digit (p.b+i)=(p.data s w).digit i := by
  have := p.enough
  have no : ¬(p.b+i=p.h ∨ p.b+i=p.h+1) := by omega
  simp [data,Stream.add,Stream.delay,bit_digit,bump,no]

theorem data_range (w : List Bool) (i : ℕ) :
    (p.data s w).digit i=0 ∨ (p.data s w).digit i=p.b := by
  induction w generalizing i with
  | nil => simp [data,Stream.finite,List.getD]
  | cons x w ih =>
    rcases lt_or_ge i p.b with early|late
    · rw [data_head p s x w early]
      unfold bump
      split
      · cases x <;> simp
      · simp
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le late
      rw [data_tail]
      exact ih i

theorem data_small (w : List Bool) : (p.data s w).Bound p.b := by
  intro i
  rcases p.data_range s w i with h|h <;> simp [h]

theorem all_blank (w : List Bool)
    (quiet : ∀ i, 0 < i → i<p.b*w.length → (p.data s w).digit i=0) :
    w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have := p.enough
    have := p.h_big
    simp only [List.length_cons, Nat.mul_succ] at quiet
    have first := quiet p.h (by omega) (by omega)
    rw [data_head p s x w (by omega)] at first
    have zero : x=false := by
      cases x with
      | false => rfl
      | true =>
        simp [bump] at first
        omega
    have rest := ih (fun i ht hi => by
      rw [← p.data_tail s x w i]
      exact quiet _ (by omega) (by omega))
    rw [List.length_cons,List.replicate_succ,zero,← rest]

end MatrixMortality.Echo.Beacon
