import Planar.Switch

/-!
# The three-fifths exit

The same exit implements translation. On a false reading of the mirror
the leading coefficient can be right, but the check bits of the table
catch the discrepancy.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {A B D E : Int} {k n : Nat} {out : Flow}

theorem Silent.exit {q : Chart} (s : Silent q) (i : Phase) :
    q.Only i 2 [.triple] ∧ q.Can i .triple ∧ q.val i=0 := by
  have all : ∀ j : Phase, q.Only j 2 [.triple] ∧ q.Can j .triple ∧ q.val j=0 := by
    rcases s with rfl|rfl <;> decide
  exact all i

theorem close (pk : 0<k) (u : Fresh B) (eq : A=P^k*(B+E)) (low : P ∣ E)
    (go : t.run [] ((Key.pay t.board .three).act (ray 1 E (B+E))) ⤳ out)
    (room : out.succeeds → 13≤k) :
    t.start .fork 0 H A B ⤳ out := by
  let j := ahead 0 (k-1)
  have s : Silent .fork := .inl rfl
  have scan := t.quiet (q := .fork) s.quiet H pk u.unit eq rfl (i := 0)
  obtain ⟨only,can,value⟩ := s.exit j
  have digit := gain_digit (s := H) (r := 2) (B := B) u (D := B+E) (d := 1) (u.add low)
    (by decide)
  have see := signal_head Chart.fork j u.unit digit (by rw [value]; decide) (by rw [value]; decide)
  rw [value,zero_add] at see
  refine scan.thenDo (fire (a := .triple) see only can (by intro; rfl) ?_ go
    (fun h => by change 12≤k-1; have := room h; omega))
  have cut := cut_pulse (q := .fork) (i := j) (s := H) (d := H)
    (D := B+E) (B := B) (t := H) (U := E) (by ring)
  rw [s.empty,zero_add] at cut
  have port := Pipe.port_act (c := H) (q := 0) (s := 1) (h := 1)
    (by decide) (by decide) E B
  rw [one_mul] at port
  exact Pipe.follow cut (Pipe.follow port (.refl _))

theorem triple (pk : 0<k) (pn : 0<n) (long : (t.paid .three n).succeeds → 13≤k) :
    t.start .fork 0 H (P^k) (1-P^n) ⤳ t.paid .three n := by
  have step := t.charge .three n
  have repay : 1-P^n+P^n=1 := sub_add_cancel _ _
  refine t.close (E := P^n) pk ?_ (by rw [repay,mul_one]) (power_hit pn) ?_ long
  · exact Fresh.sub (B := 1) (by simp [Fresh]) (power_hit pn)
  · rwa [repay]

theorem wrong_exit (safe : t.Secure) {d : Int}
    (pk : 0<k) (u : Fresh B) (eq : A=P^k*(B+P^n*D)) (pn : 0<n)
    (off : Stray n d) (lead : P ∣ D-d) :
    t.start .fork 0 H A B ⤳ dead := by
  have low := dvd_mul_of_dvd_left (power_hit pn) D
  refine t.close pk u eq low ⟨?_,False.elim⟩ False.elim
  exact fun _ hit => safe off lead (u.add low) hit

theorem negative {i : Phase} {q : Chart} {d : Int} (s : Silent q)
    (pk : 0<k) (u : Fresh B) (eq : A=P^k*D)
    (lead : P ∣ D-d) (no : d= -1 ∨ d= -2 ∨ d= -3 ∨ d= -4) :
    t.start q i ink A B ⤳ dead := by
  let j := ahead i (k-1)
  have law : ∀ l : Phase, q.val l=0 ∧ q.Only l d [] := by
    rcases s with rfl|rfl <;> rcases no with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨value,off⟩ := law j
  refine t.mute s.quiet pk u.unit eq rfl (unit_digit u lead) ?_ ?_ ?_
  · rw [value]; omega
  · rw [value]; omega
  · rwa [value,zero_add]

theorem minus_gain (pk : 0<k) (u : Fresh B) (eq : A=P^k*D)
    (lead : P ∣ D- -1) : t.start .fork 0 H A B ⤳ dead := by
  let j := ahead 0 (k-1)
  have law : ∀ l : Phase, Chart.fork.val l=0 ∧ Chart.fork.Only l (-2) [] := by decide
  obtain ⟨value,off⟩ := law j
  refine t.mute (by decide) pk u.unit eq rfl
    (gain_digit (s := H) (r := -2) u lead (by decide)) ?_ ?_ ?_
  · rw [value]; decide
  · rw [value]; decide
  · rwa [value,zero_add]

end Planar.Sieve.Test
