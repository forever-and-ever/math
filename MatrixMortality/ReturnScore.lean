import MatrixMortality.ReturnCover

/-!
# Exact balance of a segment

A score lists the ordinary digits before the marker. The marker itself
is a one that also pays for a write. Its exceptional spelling is
supplied by the inverse image under the nonlinear return.
-/

namespace MatrixMortality.ReturnHinge

/-- A silent bit or the onset of a write. -/
inductive Stroke
  | dark | bright | fire

namespace Stroke

/-- Value the reader sees. -/
def bit : Stroke → ℚ
  | bright => 1
  | _ => 0

/-- Activation at the next place. -/
def fee : Stroke → ℚ
  | fire => 1
  | _ => 0

/-- All bits paid, including the final marker. -/
def bits (q : ℚ) : List Stroke → ℚ
  | [] => 1
  | a::l => a.bit+q^7*bits q l

/-- All activation positions, including the final compulsory write. -/
def writes (q : ℚ) : List Stroke → ℚ
  | [] => q^7
  | a::l => q^7*(a.fee+writes q l)

/-- Point before the first digit, given the point after the marker. -/
def charge {q : ℚ} (g : Dial q) (l : List Stroke) (y : ℚ) :=
  bits q l+(q^7)^(l.length+1)*y-writes q l*g.mask

variable {q x y : ℚ} {g : Dial q} {s : Place q}

theorem charge_cons (g : Dial q) (a : Stroke) (l : List Stroke) (y : ℚ) :
    charge g (a::l) y = a.bit+q^7*(charge g l y-a.fee*g.mask) := by
  rw [charge,charge,bits,writes,List.length_cons,pow_succ' (q^7) (l.length+1)]
  ring

theorem spell (f : g.Fit s) {n : ℕ} (out : Exit g s n y) (l : List Stroke) :
    Live g s (g.data (charge g l (g.base-g.gain*(g.device.delta+y)))) := by
  induction l with
  | nil =>
    obtain ⟨_,gate⟩ := out.gate f
    rw [charge,bits,writes,List.length_nil,zero_add,pow_one]
    rw [show ∀ z : ℚ, 1+q^7*z-q^7*g.mask = 1+q^7*(z-g.mask) by intros; ring]
    exact Live.gate gate f (sub_add_cancel _ _)
  | cons a l ih =>
    rw [charge_cons]
    cases a with
    | dark =>
      simpa only [bit,fee,zero_mul,sub_zero,Int.cast_zero] using ih.plain f (.inl rfl)
    | bright =>
      simpa only [bit,fee,zero_mul,sub_zero,Int.cast_one] using ih.plain f (.inr rfl)
    | fire =>
      rw [show fire.bit=0 from rfl,fee,one_mul]
      exact Live.write (by rw [sub_add_cancel]; exact ih) f

end Stroke

/-- Signal coordinate in the digit chart. -/
def input {q : ℚ} (g : Dial q) (z : ℚ) := g.base-g.gain*z

/-- The six toggles at launch and after every reflection. -/
def fresh {q : ℚ} (g : Dial q) (z : ℚ) := g.v^6*g.data (input g z)

/-- A pulse prediction and its exact finite balance, including all
powers beyond the last observed bit. -/
def Balance {q : ℚ} (g : Dial q) (k : ℕ) (predicted : ℚ) :=
  ∃ l, l.length+1 = k ∧
    input g predicted + Stroke.writes q l*g.mask =
      Stroke.bits q l+(q^7)^k*input g g.device.delta

variable {q x y z : ℚ} {g : Dial q} {s : Place q} {k n : ℕ}

theorem Balance.realize (b : Balance g k x) (f : g.Fit s)
    (out : Exit g s n y) (line : z = x+(q^7)^k*y) :
    Live g s (fresh g z) := by
  obtain ⟨l,rfl,eq⟩ := b
  have full : input g z = Stroke.charge g l (input g (g.device.delta+y)) := by
    rw [line,Stroke.charge]
    unfold input at eq ⊢
    linear_combination eq
  rw [fresh,full]
  exact (Stroke.spell f out l).turnOn 6

theorem Dial.Fit.launch (f : g.Fit s) :
    IsMortal (ReturnFamily.pairGenerator g.device.clock (g.device.enter*g.device.exitChart)) ↔
      Live g s (fresh g (1+g.edge)) := by
  rw [f.mortal,f.point]
  rfl

end MatrixMortality.ReturnHinge
