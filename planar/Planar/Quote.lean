import Planar.Division

/-! The computation between the two guesses, and the exact set of
continuations from the first guess. -/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- Denominator of a contraction. -/
def Ratio.den : Ratio → Nat | .half => 2 | .third => 3 | .two | .three => 5

/-- Numerator of a contraction. -/
def Ratio.num : Ratio → Nat | .half | .third => 1 | .two => 2 | .three => 3

/-- Length of the first wait, in units of the common quotient. -/
def Ratio.wait : Ratio → Nat | .half | .third => 1 | .two | .three => 3

namespace Test
variable (t : Test) {a b : Nat}

/-- The mirror reads both the output of the first guess and the
confirmation marker of the three-fifths branch. -/
private theorem reflect (U : Int) :
    t.run ((Key.mirror.rest t.board).act (ray (Q-3*C) (L*U) (T-L*U))) ⤳
      t.run (ray (3*ink) U (1+9*U)) := by
  refine t.reader.same ?_
  change SameLine ((Pipe.port (-3*C) 0 H (-1) (by decide) (by decide)).act _) _
  rw [Pipe.port,ray,wire,Pipe.change_act,ray,wire]
  have gain : H*(Q-3*C)*L = -3*C*T*(3*ink) := by decide
  have shear : (Q-6*C)*L = 27*C*T := by decide
  refine scaled (s := -3*C*T) (by decide) ?_ ?_
  · linear_combination U*gain
  · linear_combination -P*U*shear

/-- The split and the mirror leave the pulse U/(1+9U).
Both the gain and the first digit match exactly, not just modulo P. -/
theorem guessed (pa : 0 < a) (pb : 0 < b) :
    t.leave kick T (T-27*L*P^(a+b)) a ⤳ t.bid a b := by
  let U := P^a+27*P^(a+b)
  have low : P ∣ L*U := by simp (disch := omega) [U,mod_zero,zero_pow]
  have unit : ¬P ∣ T-L*U := by rw [dvd_sub_left low]; decide
  have port : t.leave kick T (T-27*L*P^(a+b)) a ⤳
      t.run (ray (Q-3*C) (T*P^a) (T-L*U)) := by
    have before : ray kick (P^a*T) (T-27*L*P^(a+b)) =
        ray (3*C) (L*P^a) (T-27*L*P^(a+b)) := by
      unfold ray wire; congr 1
      have h : kick*T=3*C*L := by decide
      linear_combination P^a*h
    have after : ray (Q-3*C) (T*P^a) (T-L*U) =
        ray G (L*P^a) (T-27*L*P^(a+b)+ -1*(L*P^a)) := by
      rw [show T-L*U=T-27*L*P^(a+b)+ -1*(L*P^a) by unfold U; ring]
      unfold ray wire; congr 1
      have h : (Q-3*C)*T=G*L := by decide
      linear_combination P^a*h
    rw [leave,before,after]
    exact t.reader.same (Pipe.port_act _ _ _ _)
  have first := t.one (s := Q-3*C) (A := T*P^a) pa unit 1 .mirror
    (by decide) (U := L*U) low (by ring)
  have live : ¬P ∣ 1+9*U := by simp (disch := omega) [U, mod_zero, zero_pow, one_live]
  have second := t.one (s := 3*ink) (A := U) pa live 1 .arm (by decide)
    (U := 1*probe a b) (by simp (disch := omega) [probe, mod_zero, zero_pow])
    (by unfold U probe period; rw [pow_add]; ring)
  have emit := t.port (3*ink) 1 Q (-C) 1 (by decide) (by decide)
    (f := Key.arm.rest t.board) rfl (B := 1+9*U) (U := probe a b) (V := period b)
    (by unfold U probe period; rw [pow_add]; ring)
  exact port.thenDo (first.thenDo ((t.reflect U).thenDo (second.thenDo (emit.thenDo (t.decideSplit pa pb)))))

/-- The exact set of admissible payments for a given input. -/
def Offers (n : Nat) (win : Flow → Prop) : Prop :=
  ∃ (r : Ratio) (d : Nat), 7 ≤ d ∧ n=r.den*d ∧ (r=.two → 2 ∣ d) ∧ win (t.paid r (r.num*d))

/-- A choice of a proportional operation. -/
def menu (n : Nat) : Flow :=
  ⟨t.Offers n Flow.succeeds, fun k => t.Offers n (fun w => w.within k)⟩

private theorem bid_sound {n : Nat} (pb : 7 ≤ b)
    (h : (t.bid a b).within n) : (t.menu (a+b)).within n := by
  rcases h with ⟨eq,done⟩ | ⟨eq,done⟩ | ⟨⟨eq,lt⟩,done | done⟩
  · exact ⟨.half,b,pb,by change _=2*b; omega,by simp,by simpa only [Ratio.num,one_mul] using done⟩
  · exact ⟨.third,b,pb,by change _=3*b; omega,by simp,by simpa only [Ratio.num,one_mul] using done⟩
  · exact ⟨.two,b-a,lt,by change _=5*(b-a); omega,by have := done.1; omega,
      by rw [Ratio.num,← eq]; exact done.2⟩
  · exact ⟨.three,b-a,lt,by change _=5*(b-a); omega,by simp,by rw [Ratio.num,show 3*(b-a)=b by omega]; exact done⟩

theorem firstGuess {n : Nat} (pos : 0 < n) :
    t.run (wire Q kick (P^n*T) (T-27*L*P^n)) ⤳ t.menu n := by
  let B := T-27*L*P^n
  have stamp : P ∣ T-1*B := by simp (disch := omega) [B,mod_zero,zero_pow]
  have unit : ¬P ∣ B := by
    have h : P ∣ 27*L*P^n := dvd_mul_of_dvd_right (power_hit pos) _
    unfold B; rw [dvd_sub_left h]; decide
  have plain : Plain (Q+kick*1) := by decide
  have see := track_head (s := kick) unit stamp
  have pin : Only (Q+kick*1) [] := by decide
  have start : t.run (wire Q kick (P^n*T) B) ⤳ t.bids kick T B n := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have first := t.guess unit stamp plain.1 (plain.shield see) k
    change n=k+1 at eq
    rw [track, ← eq] at first
    exact first.thenDo ⟨fun h v => v.elim
      (fun u => False.elim ((Reader.wrong (r := t.reader) see pin.1 pin.2.1).1 h u)) id,Or.inr⟩
  have trial {j : Nat} (lo : 7 ≤ j) (lt : j<n) :
      t.leave kick T B (n-j) ⤳ t.bid (n-j) j := by
    have proof := t.guessed (by omega : 0 < n-j) (by omega : 0 < j)
    rw [Nat.sub_add_cancel lt.le] at proof
    exact proof
  refine start.thenDo ⟨?_,?_⟩
  · rintro m ⟨j,lo,lt,hit⟩
    have good := t.bid_sound lo ((trial lo lt).1 m hit)
    rwa [Nat.sub_add_cancel lt.le] at good
  · rintro ⟨r,d,lo,rfl,parity,win⟩
    refine ⟨r.wait*d,?_,?_,(trial ?_ ?_).2 ?_⟩
    · cases r <;> simp only [Ratio.wait] <;> omega
    · cases r <;> simp only [Ratio.wait,Ratio.den] <;> omega
    · cases r <;> simp only [Ratio.wait] <;> omega
    · cases r <;> simp only [Ratio.wait,Ratio.den] <;> omega
    · cases r <;> simp only [Ratio.den, Ratio.wait, Ratio.num, one_mul] at win ⊢
      · exact .inl ⟨by omega,win⟩
      · exact .inr (.inl ⟨by omega,win⟩)
      · exact .inr (.inr ⟨by omega, .inl ⟨by have := parity rfl; omega,
          by rwa [show 5*d-3*d=2*d by omega]⟩⟩)
      · exact .inr (.inr ⟨by omega, .inr win⟩)

end Test
end Planar.Sieve
