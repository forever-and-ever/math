import Planar.Quote

/-! # The command pulse alone cannot restart the table -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {t : Test} {n k : Nat} {h : List Bool}

private theorem direct {d : Nat} (big : 1<n) (high : 100≤d) (last : Flag.ray.bits <:+ h)
    (run : Hit t k h (crest (.q 0) kick T (T+L*Z^(n+d)))) : False := by
  let u := M+L*Z^(n+d-1)
  let b := T+L*Z^(n+d)
  have lead : kick*T-ink*b=Z*ink*(-u) := by
    have gain : kick*T=ink*L := by decide
    unfold b u
    rw [show Z^(n+d)=Z*Z^(n+d-1) by
      rw [← pow_succ',Nat.sub_add_cancel (by omega)],gain,T]
    ring
  have unit : ¬P ∣ u := by
    unfold u
    rw [dvd_add_left (dvd_mul_of_dvd_right (block_hit (by omega)) L)]
    decide
  have safe : ¬P ∣ b := pick_unit _ _ (by omega)
  have read : Reads (crest (.q 0) kick T b) 1 := by
    have piece : P ∣ kick*T-ink*1*b := by
      rw [mul_one,lead]; exact block_low (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    simpa [Chart.bit] using crest_head (q := .q 0) safe piece (by decide) (by decide)
  cases run.reading last read with
  | test neg => contradiction
  | reflect _ fire =>
    have sharp : Z^2 ∣ (q 0).tag*b+kick*T-Key.mirror.tag*b := fire.sharp (by decide) safe
    rw [Key.tag,show (q 0).tag*b+kick*T-((q 0).tag+ink)*b=Z*(ink*(-u)) by
      linear_combination lead,sq,mul_dvd_mul_iff_left (by decide : Z≠0)] at sharp
    exact unit (dvd_neg.mp ((codingPrime_isPrime.int_dvd_mul
      (block_low sharp)).resolve_left (by decide)))
  | bit bit eq more =>
    obtain rfl : bit=true := by cases bit <;> first | rfl | contradiction
    have plain : SameLine ((Pipe.cut (dye true)).act (crest (.q 0) kick T b))
        (signal (.q 1) ink (Z^1*(-u)) b) := by
      refine crest_pass (q := .q 0) ?_
      rw [show dye (q 0).bit=0 by decide,show dye true=ink by rfl,pow_one]
      linear_combination lead
    have link : Z ∣ ink*(-u)+amplitude*b := by
      have main : Z ∣ amplitude*T-ink*M := by decide
      rw [show ink*(-u)+amplitude*b=(amplitude*T-ink*M)+amplitude*L*Z^(n+d)-
        ink*L*Z^(n+d-1) by unfold b u; ring]
      exact dvd_sub (dvd_add main
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _))
        (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    exact no_cross (by decide : 1%9=1) safe link
      ⟨_,Flag.Ready.next last (by decide),by simp,more.transfer plain⟩

/-- Continuation after a command acts on the recovered unary stream. -/
def Test.issue (t : Test) (op : Command) (n : Nat) :=
  t.run [] ((Key.command t.board op).act (idle n))

theorem chosen (pn : 0<n) (grid : 9 ∣ n) (hit : (t.issue .pick n).within k) :
    ∃ a b : Nat, n+t.board.delay=a+b ∧ a%9=1 ∧ b%9=2 ∧ 4<a ∧ 100<b ∧
      Entered t k .c ink (pairSum a b) (1+pairSum a b) := by
  have high := t.board.high
  have phase := t.board.phase
  have start := (show Hit t k [] _ from hit).transfer (pick_action t.board n)
  rcases scan (Along.reset start) pn (pick_unit _ _ pn) with
    ⟨h,last,_,endAt⟩|⟨a,lt,_,slot,fire⟩
  · have loc : (q 1).advance (n-1)=q 0 := congrArg q (Fin.ext (by dsimp; omega))
    rw [loc] at last endAt
    exact (direct (by omega) high last endAt).elim
  · have idx := congrArg Fin.val (q.inj slot)
    dsimp [Chart.advance] at idx
    let b := n+t.board.delay-a
    have eq : n+t.board.delay=a+b := by unfold b; omega
    have ra : a%9=1 := by omega
    have rb : b%9=2 := by omega
    rw [eq] at fire
    obtain ⟨pa,go⟩ := launched ra rb fire
    exact ⟨a,b,eq,ra,rb,pa,by omega,go⟩

theorem rise_action (board : Board) (n : Nat) :
    SameLine ((Key.command board .rise).act (idle n))
      (signal .c H (Z^n) (1-Z^(n+board.rise+board.fee true))) := by
  have act := Pipe.port_act (c := 1) (s := H) (q := 0)
    (h := 1-Z^(board.rise+board.fee true)) (by decide) (by decide) (Z^n) (1-Z^n)
  rw [show 1-Z^n+(1-Z^(board.rise+board.fee true))*Z^n=1-Z^(n+board.rise+board.fee true) by
    simp only [pow_add]; ring] at act
  exact act

theorem raised (pn : 0<n) (hit : (t.issue .rise n).within k) :
    Paid t k true (Z^(n+t.board.rise+t.board.fee true)) 1 := by
  let m := n+t.board.rise+t.board.fee true
  have sig : Steady 1 := ⟨0,0,by decide,by ring⟩
  have base : Steady (1-Z^m) := by
    have high := t.board.margin true
    simpa [sub_eq_add_neg] using sig.from_height (-1) (by unfold m; omega : 2≤m)
  have start := (show Hit t k [] _ from hit).transfer (rise_action t.board n)
  rw [← mul_one (Z^n)] at start
  rcases scan (Along.reset start) pn base.unit with ⟨_,last,_,live⟩|⟨_,_,_,bad,_⟩
  · have done := (echo_mark sig base (by decide) (by decide) last live).2
    rwa [show 1-(1-Z^m)=Z^m by ring] at done
  · contradiction

end Planar.Sieve
