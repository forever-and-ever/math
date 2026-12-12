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


/-- Read the leading 4, then the 1 of the auxiliary pulse. -/
theorem guessed (pa : 0 < a) (pb : 0 < b) :
    t.leave (12*C) 1 (1-108*P^(a+b)) a ⤳ t.bid a b := by
  let U := P^a+27*P^(a+b)
  have unit : ¬P ∣ 1-4*U := by simp (disch := omega) [U, mod_zero, zero_pow, one_live]
  have port : t.leave (12*C) 1 (1-108*P^(a+b)) a ⤳
      t.run (ray G (4*P^a) (1-4*U)) := by
    rw [leave, show ray (12*C) (P^a*1) (1-108*P^(a+b)) =
      ray (3*C) (4*P^a) (1-108*P^(a+b)) by unfold ray wire; congr 1; ring]
    rw [show 1-4*U=1-108*P^(a+b)+ -1*(4*P^a) by unfold U; ring]
    exact t.reader.same (Pipe.port_act _ _ _ _)
  have first := t.one (s := G) (A := 4*P^a) pa unit 4 .second
    (by decide) (U := 16*U) (by simp (disch := omega) [U, mod_zero, zero_pow]) (by ring)
  have mid := t.port G 16 0 (6*ink) 13 (by decide) (by decide)
    (f := Key.second.rest t.board) rfl (B := 1-4*U) (U := U) (V := 1+9*U) (by ring)
  have live : ¬P ∣ 1+9*U := by simp (disch := omega) [U, mod_zero, zero_pow, one_live]
  have second := t.one (s := 6*ink) (A := U) pa live 1 .arm (by decide)
    (U := 1*probe a b) (by simp (disch := omega) [probe, mod_zero, zero_pow])
    (by unfold U probe period; rw [pow_add]; ring)
  have emit := t.port (6*ink) 1 Q (-C) 1 (by decide) (by decide)
    (f := Key.arm.rest t.board) rfl (B := 1+9*U) (U := probe a b) (V := period b)
    (by unfold U probe period; rw [pow_add]; ring)
  exact port.thenDo (first.thenDo (mid.thenDo (second.thenDo (emit.thenDo (t.decideSplit pa pb)))))

/-- The exact set of admissible payments for a given input. -/
def Offers (n : Nat) (win : Flow → Prop) : Prop :=
  ∃ (r : Ratio) (d : Nat), 7 ≤ d ∧ n=r.den*d ∧ win (t.paid r (r.num*d))

/-- A choice of a proportional operation. -/
def menu (n : Nat) : Flow :=
  ⟨t.Offers n Flow.succeeds, fun k => t.Offers n (fun w => w.within k)⟩

private theorem bid_sound {n : Nat} (pb : 7 ≤ b)
    (h : (t.bid a b).within n) : (t.menu (a+b)).within n := by
  rcases h with ⟨eq,done⟩ | ⟨eq,done⟩ | ⟨⟨eq,lt⟩,done | done⟩
  · exact ⟨.half,b,pb,by change _=2*b; omega,by simpa only [Ratio.num,one_mul] using done⟩
  · exact ⟨.third,b,pb,by change _=3*b; omega,by simpa only [Ratio.num,one_mul] using done⟩
  · exact ⟨.two,b-a,lt,by change _=5*(b-a); omega,by rw [Ratio.num,← eq]; exact done⟩
  · exact ⟨.three,b-a,lt,by change _=5*(b-a); omega,by rw [Ratio.num,show 3*(b-a)=b by omega]; exact done⟩

theorem firstGuess {n : Nat} (pos : 0 < n) :
    t.run (wire Q (12*C) (P^n) (1-108*P^n)) ⤳ t.menu n := by
  let B := 1-108*P^n
  have unit : ¬P ∣ B := by simp (disch := omega) [B, mod_zero, zero_pow, one_live]
  have stamp : P ∣ 1-1*B := by simp (disch := omega) [B, mod_zero, zero_pow]
  have plain : Plain (Q+12*C*1) := by decide
  have see := track_head (s := 12*C) unit stamp
  have pin : Only (Q+12*C*1) [] := by decide
  have start : t.run (wire Q (12*C) (P^n) B) ⤳ t.bids (12*C) 1 B n := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have first := t.guess unit stamp plain.1 (plain.shield see) k
    change n=k+1 at eq
    rw [track, ← eq, mul_one] at first
    exact first.thenDo ⟨fun h v => v.elim
      (fun u => False.elim ((Reader.wrong (r := t.reader) see pin.1 pin.2.1).1 h u)) id,Or.inr⟩
  have trial {j : Nat} (lo : 7 ≤ j) (lt : j<n) :
      t.leave (12*C) 1 B (n-j) ⤳ t.bid (n-j) j := by
    have proof := t.guessed (by omega : 0 < n-j) (by omega : 0 < j)
    rw [Nat.sub_add_cancel lt.le] at proof
    exact proof
  refine start.thenDo ⟨?_,?_⟩
  · rintro m ⟨j,lo,lt,hit⟩
    have good := t.bid_sound lo ((trial lo lt).1 m hit)
    rwa [Nat.sub_add_cancel lt.le] at good
  · rintro ⟨r,d,lo,rfl,win⟩
    refine ⟨r.wait*d,?_,?_,(trial ?_ ?_).2 ?_⟩
    · cases r <;> simp only [Ratio.wait] <;> omega
    · cases r <;> simp only [Ratio.wait,Ratio.den] <;> omega
    · cases r <;> simp only [Ratio.wait] <;> omega
    · cases r <;> simp only [Ratio.wait,Ratio.den] <;> omega
    · cases r <;> simp only [Ratio.den, Ratio.wait, Ratio.num, one_mul] at win ⊢
      · exact .inl ⟨by omega,win⟩
      · exact .inr (.inl ⟨by omega,win⟩)
      · exact .inr (.inr ⟨by omega, .inl (by rwa [show 5*d-3*d=2*d by omega])⟩)
      · exact .inr (.inr ⟨by omega, .inr win⟩)

end Test
end Planar.Sieve
