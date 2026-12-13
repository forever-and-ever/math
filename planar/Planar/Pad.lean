import Planar.Sidon

/-! # Translating a finite row of digits by a power of the radix -/

namespace Planar.Prism
open Mortality Compiler Tape Sieve
noncomputable section

/-- Each field starts at a negative address, so a choice can shift it right. -/
def strip (f : Int → Int) (s : Int) : Nat → List Int
  | 0 => []
  | n+1 => f s :: strip f (s+1) n

theorem strip_length (f : Int → Int) (s : Int) (n : Nat) : (strip f s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [strip,List.length_cons,ih]

theorem strip_all (Q : Int → Prop) (f : Int → Int) (s : Int) (n : Nat) :
    (∀ d ∈ strip f s n, Q d) ↔ ∀ r, s≤r → r<s+n → Q (f r) := by
  induction n generalizing s with
  | zero => simp [strip]; omega
  | succ n ih =>
    rw [strip,List.forall_mem_cons,ih]
    refine ⟨fun ⟨first,rest⟩ r low hi => ?_,fun all =>
      ⟨all s le_rfl (by omega),fun r h k => all r (by omega) (by omega)⟩⟩
    rcases low.eq_or_lt with eq|lt
    · exact eq ▸ first
    · exact rest _ (by omega) (by omega)

private theorem trim (f : Int → Int) {s : Int} {n : Nat} (e : f (s+n)=0) :
    digits (strip f s (n+1)) = digits (strip f s n) := by
  induction n generalizing s with
  | zero => simpa [strip,digits] using e
  | succ n ih =>
    have last : f (s+1+n)=0 := by convert e using 2; omega
    rw [strip,digits,ih last,strip,digits]

/-- One column inside a padded field. -/
def spot (r : Int) := if r=0 then (1:Int) else 0

private theorem single {s n : Nat} (low : s<n) :
    digits (strip spot (-(s:Int)) n) = grain^s := by
  induction s generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have blank (k : Nat) (i : Int) (pos : 0 < i) : digits (strip spot i k)=0 := by
        induction k generalizing i with
        | zero => rfl
        | succ k ih =>
          rw [strip,digits,ih (i+1) (by omega)]
          simp [spot,pos.ne']
      rw [strip,digits,blank _ _ (by omega)]
      simp [spot]
  | succ s ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [strip,digits,show -(↑(s+1):Int)+1 = -(s:Int) by omega,ih (by omega),pow_succ']
      simp [spot]; omega

variable {V : Type} (u : Ruler V)

namespace Ruler

/-- Width of all fields, including padding. -/
def width := 3*u.span+1

/-- Low digit first, from −J to 2J. -/
def row (f : Int → Int) := strip f (-(u.span:Int)) u.width

/-- Value of one field. -/
def val (f : Int → Int) := digits (u.row f)

theorem row_length (f : Int → Int) : (u.row f).length=u.width := strip_length _ _ _

theorem row_all (Q : Int → Prop) (f : Int → Int) :
    (∀ d ∈ u.row f, Q d) ↔ ∀ r, -(u.span:Int)≤r → r≤2*u.span → Q (f r) := by
  rw [row,strip_all]
  unfold width
  exact ⟨fun h r l b => h _ l (by omega),fun h r l b => h _ l (by omega)⟩

theorem sum (f g h : Int → Int) (a b : Int) :
    u.val (fun r => f r+a*g r+b*h r) = u.val f+(a:R)*u.val g+(b:R)*u.val h := by
  unfold val row
  generalize -(u.span:Int)=s
  generalize u.width=n
  induction n generalizing s with
  | zero => simp [strip,digits]
  | succ n ih =>
    simp only [strip,digits,ih,Int.cast_add,Int.cast_mul]
    ring

theorem center : u.val spot=grain^u.span := single (by unfold width; omega)

theorem translate (f : Int → Int) (outside : ∀ r, r < -(u.span:Int) ∨ u.span < r → f r=0)
    {k : Nat} (ok : k≤u.span) :
    u.val (fun r => f (r-k)) = grain^k*u.val f := by
  have shift (s : Int) (n : Nat) :
      strip (fun r => f (r-k)) s n = strip f (s-k) n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [strip,strip,ih,show s+1-k=s-k+1 by omega]
  unfold val row
  rw [shift]
  clear shift
  induction k with
  | zero => simp
  | succ k ih =>
    have room : 0<u.width := Nat.succ_pos _
    obtain ⟨n,len⟩ := Nat.exists_eq_succ_of_ne_zero room.ne'
    rw [len] at ih ⊢
    have last := trim (s := -(u.span:Int)-k) (n := n) f (outside _ (.inr (by
      unfold width at len; omega)))
    rw [strip,digits,outside _ (.inl (by omega)),show -(u.span:Int)-↑(k+1)+1= -(u.span:Int)-k by omega,
      ← last,ih (by omega),pow_succ',Int.cast_zero,zero_add,mul_assoc]

end Ruler
end
end Planar.Prism
