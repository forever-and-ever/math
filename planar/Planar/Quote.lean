import Planar.Delay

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

/-- All outcomes compatible with an exact first guess. -/
def bid (a b : Nat) : Flow :=
  fork (t.divisions a b) (check (a=2*(b-a) ∧ 0 < b-a) (t.fifths a b))

private theorem reveal (pa : 0 < a) (pb : 0 < b) :
    t.run (ray 103 (4*P^a+32*P^(a+b)) (1+4*P^a+32*P^(a+b))) ⤳ t.bid a b := by
  have unit : ¬P ∣ 1+4*P^a+32*P^(a+b) := by
    simp (disch := omega) [mod_zero, zero_pow, one_live]
  have split := t.choice (s := 103) (A := 4*P^a+32*P^(a+b)) pa unit 4 .arm .divide
    (by decide) (U := 4*probe a b) (by simp (disch := omega) [probe, mod_zero, zero_pow])
    (by unfold probe; rw [pow_add]; ring)
  have cost : 1+4*P^a+32*P^(a+b)+1*probe a b = period b := by
    unfold probe period
    rw [pow_add]
    ring
  have left := t.port 103 4 0 107 1 (by decide) (by decide) (f := Key.arm.rest t.board) rfl cost
  have right := t.port 103 4 8000 1 1 (by decide) (by decide) (f := Key.divide.rest t.board) rfl cost
  refine split.thenDo ((left.thenDo (t.divide pa pb)).fork (right.thenDo ?_))
  have after := t.waitFor pa pb 0
  rw [waiting, show 2*residual a b 0 = probe a b by unfold residual probe period x; ring] at after
  exact after

theorem guessed (pa : 0 < a) (pb : 0 < b) :
    t.run (ray 101 (P^a) (1-32*P^(a+b)+ -4*P^a)) ⤳ t.bid a b := by
  have unit : ¬P ∣ 1-32*P^(a+b)+ -4*P^a := by
    simp (disch := omega) [mod_zero, zero_pow, one_live]
  have hit := t.one (s := 101) (A := P^a) pa unit 1 .second (by decide) (U := 1*(4*P^a+32*P^(a+b)))
    (by simp (disch := omega) [mod_zero, zero_pow]) (by ring)
  exact hit.thenDo ((t.port 101 1 0 103 2 (by decide) (by decide) rfl
    (by ring : 1-32*P^(a+b)+ -4*P^a+2*(4*P^a+32*P^(a+b))=1+4*P^a+32*P^(a+b))).thenDo
      (t.reveal pa pb))

/-- A possible continuation after j positions of a first wait on length n. -/
def Offers (n j : Nat) (win : Flow → Prop) : Prop :=
  ∃ (r : Ratio) (m : Nat), 0 < m ∧ n=r.den*m ∧ j<r.wait*m ∧ win (t.paid r (r.num*m))

/-- All legal quotients requiring a strictly longer wait. -/
def menu (n j : Nat) : Flow :=
  ⟨t.Offers n j Flow.succeeds, fun k => t.Offers n j (fun w => w.within k)⟩

private theorem bid_sound {n a b : Nat} (pb : 0 < b)
    (h : (t.bid a b).within n) : (t.menu (a+b) (b-1)).within n := by
  rcases h with (⟨eq, done⟩ | ⟨eq, done⟩) | ⟨⟨eq, lt⟩, done | done⟩
  · exact ⟨.half, b, pb, by change _=2*b; omega, by change _<1*b; omega,
      by simpa only [Ratio.num, one_mul] using done⟩
  · exact ⟨.third, b, pb, by change _=3*b; omega, by change _<1*b; omega,
      by simpa only [Ratio.num, one_mul] using done⟩
  · exact ⟨.two, b-a, lt, by change _=5*(b-a); omega, by change _<3*(b-a); omega,
      by rw [Ratio.num, ← eq]; exact done⟩
  · exact ⟨.three, b-a, lt, by change _=5*(b-a); omega, by change _<3*(b-a); omega,
      by rw [Ratio.num, show 3*(b-a)=b by omega]; exact done⟩

private theorem extend {a b : Nat} :
    fork (t.menu (a+(b+1)) (b+1)) (t.bid a (b+1)) ⤳ t.menu (a+(b+1)) b := by
  constructor
  · intro k h
    rcases h with ⟨r, m, pos, eq, later, done⟩ | now
    · exact ⟨r, m, pos, eq, by omega, done⟩
    · exact t.bid_sound (Nat.succ_pos _) now
  · rintro ⟨r, m, pos, eq, later, done⟩
    by_cases long : b+1 < r.wait*m
    · exact .inl ⟨r, m, pos, eq, long, done⟩
    right
    cases r <;> simp only [Ratio.den, Ratio.wait, Ratio.num, one_mul] at eq later long done
    · exact .inl (.inl ⟨by omega, by rwa [show b+1=m by omega]⟩)
    · exact .inl (.inr ⟨by omega, by rwa [show b+1=m by omega]⟩)
    · exact .inr ⟨by omega, .inl (by rwa [show a=2*m by omega])⟩
    · exact .inr ⟨by omega, .inr (by rwa [show b+1=3*m by omega])⟩

theorem firstGuess (pa : 0 < a) (pb : 0 < b) :
    t.run (wire 7000 1 (P^a) (1-32*P^(a+b))) ⤳ t.menu (a+b) b := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    have unit : ¬P ∣ 1-32*P^(a+1+b) := by
      simp (disch := omega) [mod_zero, zero_pow, one_live]
    by_cases last : a=0
    · subst a
      have see := wire_sees (d := 1) 7000 1 unit (A := P^(0+1)) (x := 1)
        (by ring) (by simp (disch := omega) [mod_zero, zero_pow])
      have pin : Only (7000+1*1) [] := by decide
      refine (Reader.wrong (r := t.reader) see pin.1 pin.2.1).reject ?_
      rintro ⟨r, m, pos, eq, late, _⟩
      cases r <;> simp only [Ratio.den, Ratio.wait] at eq late <;> omega
    have ha : 0 < a := by omega
    have see := wire_zero 7000 1 unit (power_hit ha)
    have pin : Only 7000 [.first,.split] := by decide
    rw [pow_succ']
    have more := Pipe.zero (src := 7000) (s := 1) (dst := 7000) (t := 1)
      (A := P^a) (B := 1-32*P^(a+1+b)) (h := 0) (by decide) (by decide)
    rw [zero_mul, add_zero] at more
    have now := Pipe.zero (src := 7000) (s := 1) (dst := 0) (t := 101)
      (A := P^a) (B := 1-32*P^(a+1+b)) (h := -4) (by decide) (by decide)
    have paths := Reader.double (r := t.reader) (a := Key.first) (b := Key.split)
      see pin.1 pin.2.1 more now
    rw [show a+1+b=a+(b+1) by omega] at paths ⊢
    exact paths.thenDo (((ih ha (by omega : 0 < b+1)).fork (t.guessed ha (Nat.succ_pos b))).thenDo
      t.extend)

end Test
end Planar.Sieve
