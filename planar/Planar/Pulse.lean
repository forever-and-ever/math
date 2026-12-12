import Planar.Guess

/-!
# Pulse calculus

A forced scan has only the first marker as an exit. A free scan also
offers every split before that marker. The marker may be an ordinary bit,
a change of coordinates or a dead end.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- The denominator is one modulo the coding prime. -/
def Fresh (B : Int) := P ∣ B-1

theorem Fresh.unit {B : Int} (f : Fresh B) : ¬P ∣ B := by
  intro bad
  exact (by decide : ¬P ∣ 1) (by simpa only [sub_sub_cancel] using dvd_sub bad f)

theorem Fresh.same {B D d : Int} (f : Fresh B) (x : P ∣ D-d) : P ∣ D-d*B := by
  rw [show D-d*B=(D-d)-d*(B-1) by ring]
  exact dvd_sub x (dvd_mul_of_dvd_right f _)

theorem advance_phase {i j : Phase} {k : Nat} (eq : (i.val+k)%13=j.val) : ahead i k=j :=
  Fin.ext eq

namespace Test
variable {q : Chart} {i j : Phase} {s d A B D : Int} {v w : Vec2} {k : Nat}

/-- At the beginning of a new scan. -/
def start (t : Test) (q : Chart) (i : Phase) (s A B : Int) :=
  t.lane q i 0 (wire (q.atBit i) s A B)

/-- After k−1 blanks, just before reading the pulse. -/
def atPulse (t : Test) (q : Chart) (i : Phase) (s D B : Int) (k : Nat) :=
  t.lane q i (k-1) (signal q i s D B 0)

theorem start_here (t : Test) (q : Chart) (i : Phase) (s A B : Int) :
    t.run [] (wire (q.atBit i) s A B) ⤳ t.start q i s A B :=
  t.enter q i _

theorem unfold_scan (t : Test) (q : Chart) (s : Int)
    (pos : 0<k) (unit : ¬P ∣ B) (eq : A=P^k*D) (phase : ahead i (k-1)=j) :
    t.start q i s A B ⤳ fork (t.atPulse q j s D B k) (t.bids q i s D B (k-1)) := by
  have walk := t.scan q i s D unit (k-1) 0
  rw [phase,zero_add] at walk
  rw [eq,start,show P^k*D=P^(k-1+1)*D by rw [Nat.sub_add_cancel pos]]
  exact walk

theorem quiet (t : Test) (closed : q≠.guess ∧ q≠.confirm ∧ q≠.cross) (s : Int)
    (pos : 0<k) (unit : ¬P ∣ B) (eq : A=P^k*D) (phase : ahead i (k-1)=j) :
    t.start q i s A B ⤳ t.atPulse q j s D B k := by
  refine (t.unfold_scan q s pos unit eq phase).thenDo ⟨?_,Or.inl⟩
  rintro n (here | ⟨_,_,slot,_⟩)
  · exact here
  · exact False.elim ((Chart.slots slot).1.elim closed.1 (fun h => h.elim closed.2.1 closed.2.2))

theorem mute (t : Test) (closed : q≠.guess ∧ q≠.confirm ∧ q≠.cross)
    (pos : 0<k) (unit : ¬P ∣ B) (eq : A=P^k*D) (phase : ahead i (k-1)=j)
    (digit : P ∣ s*D-ink*d*B) (lo : -100 ≤ q.val j+d) (hi : q.val j+d≤30000)
    (none : q.Only j (q.val j+d) []) : t.start q i s A B ⤳ dead :=
  (t.quiet closed s pos unit eq phase).thenDo
    (t.blocked _ (signal_head _ _ unit digit lo hi) none)

/-- When a marker changes one bit, ordinary deletion preserves the
history but the estimate on the number of clean bits starts again at zero. -/
theorem erase (t : Test) {b : Bool} (k : Nat) (see : Reads v d)
    (one : q.Only i d [Key.bit b]) (ok : q.allows i b)
    (act : SameLine ((Pipe.cut (dye b)).act v) w) :
    t.lane q i k v ⤳ t.lane q (ahead i 1) 0 w := by
  constructor
  · rintro n ⟨h,hist,hit⟩
    obtain ⟨x,mem,m,lt,tail⟩ := hit.options hist see one
    obtain rfl : x=Key.bit b := List.mem_singleton.mp mem
    rw [Key.bit_record,Key.bit_act] at tail
    exact ⟨_,hist.push ok,(tail.transfer act).weaken lt.le⟩
  · intro win h _
    exact write b ((t.same _ act).2 (win _ (Chart.clean_zero _ _ _)))

/-- Invoke the loaded table. -/
def pending (t : Test) (n : Nat) := t.run [] (t.board.load.act (ray 1 (P^n) 1))

/-- Subtract a fixed cost if a positive length will remain. -/
def pay (t : Test) (k n : Nat) := Flow.check (k<n) (t.pending (n-k))

/-- Exit with the indicated charge. -/
def paid (t : Test) (r : Ratio) (n : Nat) := t.pay (t.board.fee r) n

theorem big {t : Test} {r : Ratio} {n : Nat} (win : (t.paid r n).succeeds) : 100<n :=
  lt_of_le_of_lt (t.board.margin r) win.1

theorem charge (t : Test) (r : Ratio) (n : Nat) :
    t.run [] ((Key.pay t.board r).act (ray 1 (P^n) 1)) ⤳ t.paid r n := by
  rw [Key.pay,Pipe.chain_act]
  by_cases lt : t.board.fee r<n
  · rw [paid,pay,Flow.passed lt]
    have eq : SameLine ((Pipe.drain (t.board.fee r)).act (ray 1 (P^n) 1))
        (ray 1 (P^(n-t.board.fee r)) 1) := by
      have step := Pipe.drain_act (t.board.fee r) (P^(n-t.board.fee r)) 1
      rwa [← pow_add,Nat.add_sub_of_le lt.le] at step
    exact t.same _ (t.board.load.congruent eq)
  · rw [paid,pay,Flow.failed lt]
    refine ⟨fun _ hit => ?_,False.elim⟩
    have alive := (Pipe.drain (t.board.fee r)).nz
      (wire_nonzero 0 1 (P^n) (by decide : ¬P ∣ 1))
    have live := t.board.load.back alive (hit.localAt (t.board.load.nz alive))
    exact False.elim (lt (Pipe.drain_bound live))

end Test

theorem cut_change {q : Chart} {i : Phase} {b : Bool} {d s t D B U : Int}
    (pulse : q.atBit i+d=dye b+P*q.atBit (ahead i 1)) (eq : s*D=d*B+t*U) :
    SameLine ((Pipe.cut (dye b)).act (signal q i s D B 0))
      (wire (q.atBit (ahead i 1)) t U B) := by
  rw [signal,wire,Pipe.cut_act,wire,pow_one]
  refine scaled (s := P) (by decide) ?_ rfl
  linear_combination P*B*pulse + P*eq

theorem cut_pulse {q : Chart} {i : Phase} {s d t D B U : Int}
    (eq : s*D=d*B+t*U) :
    SameLine ((Pipe.cut (q.atBit i+d)).act (signal q i s D B 0)) (ray t U B) := by
  rw [signal,wire,Pipe.cut_act,ray,wire,pow_one]
  refine scaled (s := P) (by decide) ?_ rfl
  linear_combination P*eq

end Planar.Sieve
