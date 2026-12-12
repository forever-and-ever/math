import Planar.Miss

/-!
# The second split

Only an isolated negative pulse, exactly one position into a period,
can survive the split. There is then only one possible change of
coordinates.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

theorem Fresh.sub {B A : Int} (u : Fresh B) (low : P ∣ A) : Fresh (B-A) := by
  unfold Fresh
  rw [sub_right_comm]
  exact dvd_sub u low

theorem Fresh.add {B A : Int} (u : Fresh B) (low : P ∣ A) : Fresh (B+A) := by
  unfold Fresh
  rw [add_sub_right_comm]
  exact dvd_add u low

namespace Test
variable (t : Test) {D B d : Int} {f k n : Nat}

private theorem split_frame (f : Nat) (D B : Int) :
    t.leave ink D B f ⤳ t.start .split 0 G (P^f*D) (B+P^f*D) := by
  have step := Pipe.port_act (c := ink) (q := Chart.split.atBit 0) (s := G) (h := 1)
    (by decide) (by decide) (P^f*D) B
  rw [one_mul] at step
  exact (t.same [] step).thenDo (t.start_here _ _ _ _ _)

private theorem split_digit {V : Int} (fresh : Fresh V) (lead : P ∣ D-d) :
    P ∣ G*D-ink*(2*d)*V := by
  rw [show G*D-ink*(2*d)*V=(G-2*ink)*D+2*ink*(D-d*V) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (by decide : P ∣ G-2*ink) D)
    (dvd_mul_of_dvd_right (fresh.same lead) _)

theorem bad_split (pf : 0<f) (u : Fresh B) (lead : P ∣ D-d)
    (no : d=1 ∨ d=2 ∨ d= -3 ∨ d = -2 ∨ (d = -1 ∧ f%13≠1)) :
    t.leave ink D B f ⤳ dead := by
  have fresh := u.add (dvd_mul_of_dvd_left (power_hit pf) D)
  let i := ahead 0 (f-1)
  have trouble (j : Phase) (allow : d=1 ∨ d=2 ∨ d= -3 ∨ d = -2 ∨ d = -1 ∧ j≠0) :
      Chart.split.Only j (Chart.split.val j+2*d) [] ∧
      -100 ≤ Chart.split.val j+2*d ∧ Chart.split.val j+2*d≤30000 := by
    have finite : ∀ j : Phase, ∀ z ∈ ([1,2,-3,-2,-1] : List Int), z ≠ -1 ∨ j≠0 →
        Chart.split.Only j (Chart.split.val j+2*z) [] ∧
        -100 ≤ Chart.split.val j+2*z ∧ Chart.split.val j+2*z≤30000 := by decide
    refine finite j d (by simp; omega) ?_
    by_cases eq : d= -1
    · exact .inr ((allow.resolve_left (by omega) |>.resolve_left (by omega)
        |>.resolve_left (by omega) |>.resolve_left (by omega)).2)
    · exact .inl eq
  have phase : i=0 → f%13=1 := by
    intro hit
    have eq : (0+(f-1))%13=0 := congrArg Fin.val hit
    omega
  obtain ⟨off,lo,hi⟩ := trouble i
    (no.imp_right fun h => h.imp_right fun a => a.imp_right fun b => b.imp_right fun e =>
      ⟨e.1,mt phase e.2⟩)
  exact (t.split_frame f D B).thenDo
    (t.mute (q := .split) (by decide) pf fresh.unit rfl rfl
      (split_digit fresh lead) lo hi off)

theorem test_split {q : Chart} (clear : q.atBit 0=0) (pf : 0<f) (rf : f%13=1) (fresh : Fresh B) (lead : P ∣ D- -1)
    {V U : Int} (den : B+P^f*D=V) (num : D+V=U) {out : Flow}
    (go : t.start q 0 ink U (V-2*U) ⤳ out)
    (room : out.succeeds → 14≤f) : t.leave ink D B f ⤳ out := by
  have good : Fresh V := den ▸ fresh.add (dvd_mul_of_dvd_left (power_hit pf) D)
  have scan := t.quiet (q := .split) (i := 0) (j := 0) (by decide) G pf good.unit
    (A := P^f*D) rfl (advance_phase (by change (0+_)%13=0; omega))
  have see := signal_head Chart.split 0 good.unit (split_digit good lead) (by decide) (by decide)
  have begin := t.split_frame f D B
  rw [den] at begin
  refine begin.thenDo (scan.thenDo (fire (a := .test) see (by decide) (by decide)
    (by intro; rfl) ?_ ((t.start_here _ _ _ _ _).thenDo go) (fun h => by change 13≤f-1; have := room h; omega)))
  have first := cut_pulse (q := .split) (i := 0) (s := G) (d := -G) (t := G)
    (D := D) (B := V) (U := U) (by linear_combination G*num)
  have step := Pipe.port_act (c := G) (q := (0:Int)) (s := ink)
    (h := -2) (by decide) (by decide) U V
  rw [show V+ -2*U=V-2*U by ring] at step
  rw [clear]
  exact Pipe.follow first step

/-- A forbidden split can be ignored when following the ordinary scan. -/
theorem uninterrupted {q : Chart} {i j : Phase}
    (pf : 0<f) (u : Fresh B) (lead : P ∣ D-d) (phase : ahead i (f-1)=j)
    (no : d=1 ∨ d=2 ∨ d= -3 ∨ d = -2 ∨ (d = -1 ∧ j≠1)) :
    t.start q i ink (P^f*D) B ⤳ t.atPulse q j ink D B f := by
  refine (t.unfold_scan q ink pf u.unit rfl phase).thenDo ⟨?_,Or.inl⟩
  rintro n (done | ⟨k,early,slot,hit⟩)
  · exact done
  have offset : (i.val+k)%13=0 := congrArg Fin.val (Chart.slots slot).2
  have dj : j.val=(i.val+(f-1))%13 := congrArg Fin.val phase.symm
  have fail : d=1 ∨ d=2 ∨ d= -3 ∨ d = -2 ∨ d = -1 ∧ (f-1-k)%13≠1 := by
    have shift : (f-1-k)%13=1 → j=1 := fun eq => Fin.ext (by change j.val=1; omega)
    exact no.imp_right fun h => h.imp_right fun a => a.imp_right fun b => b.imp_right fun e =>
      ⟨e.1,mt shift e.2⟩
  exact False.elim ((t.bad_split (by omega : 0<f-1-k) u lead fail).1 n hit)

end Test
end Planar.Sieve
