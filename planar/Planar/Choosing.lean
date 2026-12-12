import Planar.Reader

/-!
# The first split and the two direct routes

Translation reloads the table beyond its initial blank stretch.
A choice command reaches a split, or exits directly on Q2. Reading
the first positive pulse ordinarily leaves a negative one which
cannot pass, even if another split is attempted.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Chart Calendar
open Planar.Shuttle (Drop)

private theorem launch (c : Chart) (n h : Nat) :
    SameLine (((Pipe.port 1 gain (1+Z^h) (by decide) (by decide)).chain
      (Pipe.offset c)).act (idle n)) (signal c (Z^n) (1+Z^(n+h))) := by
  have act := Pipe.port_act (c := 1) (s := gain)
    (h := 1+Z^h) (by decide) (by decide) (Z^n) (1-Z^n)
  rw [show 1-Z^n+(1+Z^h)*Z^n=1+Z^(n+h) by rw [pow_add]; ring] at act
  exact Pipe.follow act (offset_act _ _ _)

theorem pick_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .pick).act (idle n))
      (signal ⟨true,1⟩ (Z^n) (1+Z^(n+board.delay))) :=
  launch _ _ _

theorem rise_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .rise).act (idle n))
      ((board.load board.rise).act (ray 1 (Z^n) 1)) := by
  have move := Pipe.port_act (c := 1) (s := 1) (h := 1)
    (by decide) (by decide) (Z^n) (1-Z^n)
  rw [one_mul,sub_add_cancel] at move
  exact Pipe.follow move (.refl _)

variable {t : Test} {r : Ribbon} {n k : Nat}

theorem raised :
    (∀ j, (t.issue .rise n).within j → (t.pending (n+t.board.rise) t.board.rise).within j) ∧
    ((t.pending (n+t.board.rise) t.board.rise).succeeds → (t.issue .rise n).succeeds) := by
  rw [Test.pending,Nat.add_sub_cancel]
  exact t.same [] (rise_action t.board n)

private theorem no_return {x : Live} {b : Rat} {i m : Int}
    (law : Follows Z x) (pos : 0<m) (atPulse : i=(m-1)%7)
    (ok : passes true i 1)
    (go : x (.row true i false) ((Z : Rat)^m*(-1)) b) : False := by
  have minus : Low Z (-1) (-1) := ⟨0,by simp⟩
  have read := (law _ _ _ _ _ pos (by decide) (by decide) minus go).2
  simp [passes] at ok
  simp only [onCycle,passes,Bool.true_eq,if_true,beq_iff_eq,Bool.and_eq_true,
    Bool.or_eq_true] at read
  rcases read with ⟨pass,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,bad,_⟩|⟨_,f,lo,_,clock,step⟩
  · omega
  · contradiction
  · contradiction
  · contradiction
  have hit := (law _ _ _ _ _ (by omega : 0<f) (by decide) (by decide) minus step).2
  simp [onCycle,passes] at hit
  omega

theorem chosen (load : t.board.load=r.load) (pn : 0<n) (hit : (t.issue .pick n).within k) :
    ∃ m, Drop (n+t.board.delay) m ∧ Paid t k (Z^m) 1 := by
  let m := n+t.board.delay
  let i := ((1 : Int)+n)%7
  have high := t.board.high
  have phase := t.board.phase
  have index : i=((m : Int)-1)%7 := by unfold i m; omega
  have big : 0<m := by unfold m; omega
  have start := (show Hit t k [] _ from hit).transfer (pick_action t.board n)
  have base : Steady (1+Z^m) := by simpa using Tone.one.from_height 1 big
  have signal := active_cast (lane := .row true 1 false) base (Along.reset start)
  have launch : active t k (.row true 1 false) ((Z : Rat)^(n : Int)*1) (1+Z^m : Rat) := by
    simpa only [zpow_natCast,Int.cast_pow,Int.cast_add,Int.cast_one,mul_one] using signal
  have law := reader load k
  have read : onCycle Z (active t k) true i n 1 1 (1+Z^m) :=
    (law _ _ _ _ _ (by omega : (0 : Int)<n) (by decide) (by decide) ⟨0,by simp⟩ launch).2
  rcases read with ⟨pass,go⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,_,mark,go⟩|⟨_,f,lo,le,clock,go⟩
  · refine (no_return (b := 1+Z^m) law (by omega : (0 : Int)<m) index pass ?_).elim
    simpa using go
  · contradiction
  · contradiction
  · refine ⟨m,.level rfl (by omega),active_empty (lane := .pay) (t := t) (n := k) (v := Z^m) ?_⟩
    simpa using go
  · obtain ⟨a,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0≤f)
    let b := m-a
    have eq : m=a+b := by unfold b m; omega
    have ready : Entered t k ⟨false,0⟩ (Z^a) (1+Z^(a+b)+Z^a) := by
      refine active_drop (lane := .row false 0 true) ?_
      simpa only [zpow_natCast,mul_one,Int.cast_add,Int.cast_one,Int.cast_pow,eq] using go
    rw [show n+t.board.delay=a+b from eq]
    exact outcomes load (by omega) (by unfold i at clock; unfold m at eq; omega)
      (by unfold m at eq; omega) ready

end Planar.Sieve
