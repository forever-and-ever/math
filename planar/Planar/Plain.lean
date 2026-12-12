import Planar.Surplus

/-! # Reading the zero background -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart Calendar

variable {t : Test} {n k : Nat} {h : List Bool} {v b d : Int}

theorem on_bare (pk : 0<k) (sig : Tone v d) (den : Steady b)
    (nz : d≠0) (small : |d|<100) (run : Arrive t n .c ink v b k) :
    onZero (active t n) k d v b := by
  rcases run with ⟨l,last,cold,hit⟩|⟨_,_,_,bad,_⟩
  · rw [show c.advance (k-1)=c by rfl] at last hit
    have read : Reads (crest .c ink v b) d := by simpa [bit] using sig.sees (q := .c) den small
    have turn : Reading t n _ _ _ .zero := hit.reading last read
    cases turn with
    | bit bit eq more =>
      have one : bit=true := by cases bit <;> simp at eq ⊢; contradiction
      subst bit
      change d=1 at eq
      refine ⟨eq,.inl ?_⟩
      have step : Along t n c ink (v-b) b := by
        refine Along.after (q := c) last (fun _ => rfl) (more.transfer ?_)
        exact crest_pass (by rw [show dye c.bit=0 by decide,show dye true=ink by rfl]; ring)
      exact ⟨v-b,b,(Int.cast_sub _ _).symm,rfl,den,step⟩
    | arm eq ok fire =>
      have late : 1<k := by
        have bad : k≠1 := fun e => cold rfl e ok
        omega
      subst d
      exact ⟨rfl,.inr ⟨by omega,v-b,v,(Int.cast_sub _ _).symm,rfl,sig,
        fire.transfer (arm_action _ _ _)⟩⟩
    | triple eq fire =>
      subst d
      exact (fire.reject (by decide) den.unit (sig.sameMark den ink) (by decide)).elim
  · contradiction

theorem echo_mark (sig : Tone v d) (den : Steady b) (nz : d≠0) (small : |d|<100)
    (last : Flag.zero.bits <:+ h) (hit : Hit t n h (crest .c H v b)) :
    d=1 ∧ Paid t n true (v-b) v := by
  have size := abs_lt.mp small
  have read : Reads (crest .c H v b) d := by
    simpa [bit] using crest_head (q := .c) den.unit (sig.scales den (s := H) (by decide))
      (by omega) (by omega)
  cases hit.reading last read with
  | arm eq _ fire =>
    subst d
    exact (fire.reject (by decide) den.unit (sig.sameMark den H) (by decide)).elim
  | bit bit eq more =>
    obtain rfl : bit=true := by cases bit <;> first | rfl | exact (nz eq).elim
    change d=1 at eq
    rw [eq] at sig
    exact (more.overrun last (fun _ => rfl) den.unit (d := -1) (by decide)
      (sig.sameMark den H) (by decide)).elim
  | triple eq fire => exact ⟨eq,fire.transfer (triple_action _ _ _)⟩

theorem on_echo (sig : Tone v d) (den : Steady b) (nz : d≠0) (small : |d|<100)
    (run : Arrive t n .c H v b k) :
    d=1 ∧ active t n (.pay true) ((v : Rat)-b) v := by
  rcases run with ⟨_,last,_,hit⟩|⟨_,_,_,bad,_⟩
  · obtain ⟨rfl,endAt⟩ := echo_mark sig den nz small last hit
    exact ⟨rfl,v-b,v,(Int.cast_sub _ _).symm,rfl,sig,endAt⟩
  · contradiction

end Planar.Sieve
