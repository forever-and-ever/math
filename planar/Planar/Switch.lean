import Planar.Turn

/-!
# A single gate for both readings of a one

On a zero background a pulse can be read by the ordinary deletion
or by the matrix that also adds the residual to the denominator.
The two fifths use opposite readings of exactly the same bit.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

namespace Flow
variable {a b c d : Flow}

theorem both (f : a ⤳ c) (g : b ⤳ d) : fork a b ⤳ fork c d :=
  ⟨fun n h => Or.imp (f.1 n) (g.1 n) h, Or.imp f.2 g.2⟩

theorem left (f : a ⤳ c) (g : b ⤳ dead) : fork a b ⤳ c :=
  ⟨fun n h => Or.elim h (f.1 n) (fun x => False.elim (g.1 n x)),fun h => .inl (f.2 h)⟩

theorem right (f : a ⤳ dead) (g : b ⤳ c) : fork a b ⤳ c :=
  ⟨fun n h => Or.elim h (fun x => False.elim (f.1 n x)) (g.1 n),fun h => .inr (g.2 h)⟩

end Flow

namespace Test
variable {t : Test} {q r : Chart} {i j l : Phase} {a : Key} {v w u : Vec2}
  {k : Nat} {A B D E V : Int} {out : Flow}

/-- The two possible readings of a one. The first extends the history;
the other consumes its preceding word and resets the history. -/
theorem choice (see : Reads v 1) (two : q.Only i 1 [.one,a])
    (ok : q.Can i a) (reset : ∀ h, a.record h=[])
    (history : ∀ h, q.Seen i h → r.Seen j (h++[true]))
    (one : SameLine ((Pipe.cut ink).act v) u)
    (act : SameLine ((a.fire t.board).act v) w) (go : t.run [] w ⤳ out)
    (room : out.succeeds → a.pre.length≤k) :
    t.lane q i k v ⤳ fork (t.lane r j 0 u) out := by
  constructor
  · rintro n ⟨h,hist,hit⟩
    obtain ⟨x,mem,m,lt,tail⟩ := hit.options hist see two
    rcases List.mem_cons.mp mem with rfl|last
    · change Hit t m (h++[true]) _ at tail
      rw [show Key.one=Key.bit true by rfl, Key.bit_act] at tail
      exact .inl ⟨_,history h hist,(tail.transfer one).weaken lt.le⟩
    · obtain rfl := List.mem_singleton.mp last
      rw [reset] at tail
      exact .inr (go.1 n ((tail.transfer act).weaken lt.le))
  · rintro (win|win) h clean
    · exact write true ((t.same _ one).2 (win _ (Chart.clean_zero _ _ _)))
    · refine prepend (clean.has (room win) ok) ?_
      rw [reset]
      exact (t.same [] act).2 (go.2 win)

/-- The zero background. The two permissions differ only in the positions
where the ordinary reader might have seen a one. -/
def Silent (q : Chart) := q=.fork ∨ q=.trap

instance (q : Chart) : Decidable (Silent q) := by unfold Silent; infer_instance

theorem Silent.quiet (s : Silent q) : q≠.guess ∧ q≠.confirm ∧ q≠.cross := by
  rcases s with rfl|rfl <;> decide

theorem Silent.empty (s : Silent q) (j : Phase) : q.atBit j=0 := by
  have z : ∀ i : Phase, q.atBit i=0 := by rcases s with rfl|rfl <;> decide
  exact z j

variable (t)

/-- The comparison exposes a one after k steps. Either delete it and stay
in the same coordinates, or change to the guessing background. -/
theorem arm (s : Silent q) (pq : r.atBit 0=Chart.guess.atBit 0)
    (pk : 0<k) (fresh : Fresh B) (eq : A=P^k*(B+E)) (low : P ∣ E)
    (phase : ahead i (k-1)=j) (permit : q.allows j true) (den : B+E=V)
    (go : t.start r 0 ink E V ⤳ out) (room : out.succeeds → 14≤k) :
    t.start q i ink A B ⤳ fork (t.start q (ahead j 1) ink E B) out := by
  have scan := t.quiet s.quiet ink pk fresh.unit eq phase
  have two : ∀ m : Phase, q.Only m 1 [.one,.arm] ∧ q.Can m .arm := by
    rcases s with rfl|rfl <;> decide
  have see : Reads (signal q j ink (B+E) B 0) 1 := by
    have seen := signal_head q j fresh.unit (s := ink) (d := 1)
      (D := B+E) (by simp only [mul_one,mul_add,add_sub_cancel_left]; exact dvd_mul_of_dvd_right low _)
    rcases s with rfl|rfl <;> exact seen (by change -100 ≤ 0+1; decide) (by change 0+1≤30000; decide)
  have cut := cut_pulse (q := q) (i := j) (s := ink) (d := ink) (t := ink)
    (D := B+E) (B := B) (U := E) (by ring)
  rw [s.empty j,zero_add] at cut
  refine scan.thenDo (choice (a := .arm) see (two j).1 (two j).2 (by intro; rfl)
    (fun _ h => h.push permit) ?_ ?_ ((t.start_here r 0 ink E V).thenDo go)
    (fun h => by change 13≤k-1; have := room h; omega))
  · rw [s.empty]
    exact cut
  · have port := Pipe.port_act (c := ink) (q := Chart.guess.atBit 0) (s := ink) (h := 1)
      (by decide) (by decide) E B
    rw [one_mul,den] at port
    rw [pq]
    exact Pipe.follow cut port

/-- Mirror is the second possible reading of a one on the guessing pattern. -/
theorem reflect (pk : 0<k) (fresh : Fresh B) (eq : A=P^k*(B+E)) (low : P ∣ E)
    (phase : ahead i (k-1)=0)
    (go : t.start .fork 0 H (-E) (B-E) ⤳ out) (room : out.succeeds → 10≤k) :
    t.start .confirm i ink A B ⤳ fork (t.start .confirm 1 ink E B) out := by
  have one : P ∣ B+E-1 := fresh.add low
  have scan := t.uninterrupted (q := .confirm) (d := 1) pk fresh one phase (.inl rfl)
  rw [← eq] at scan
  have see := signal_head Chart.confirm 0 fresh.unit (unit_digit fresh one) (by decide) (by decide)
  have cut := cut_pulse (q := .confirm) (i := 0) (s := ink) (d := ink) (t := ink)
    (D := B+E) (B := B) (U := E) (by ring)
  refine scan.thenDo (choice (a := .mirror) see (by decide) (by decide) (by intro; rfl)
    (r := .confirm) (j := 1) (fun _ h => h.push (by decide)) ?_ ?_
    ((t.start_here _ _ _ _ _).thenDo go)
    (fun h => by change 9≤k-1; have := room h; omega))
  · exact cut_change (q := .confirm) (i := 0) (b := true) (d := ink)
      (by decide) (by ring)
  · have port := Pipe.port_act (c := ink) (q := 0) (s := -H) (h := -1)
      (by decide) (by decide) E B
    rw [neg_one_mul,← sub_eq_add_neg] at port
    rw [show wire 0 (-H) E (B-E)=wire (Chart.fork.atBit 0) H (-E) (B-E) by
      rw [show Chart.fork.atBit 0=0 by decide]; simp only [wire,mul_neg,neg_mul]] at port
    exact Pipe.follow cut port

end Test
end Planar.Sieve
