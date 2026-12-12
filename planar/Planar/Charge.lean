import Planar.BoundaryLine

/-!
# Charging an exit

The exit advances three charges and starts scanning the address
table two charges in. Its net cost is one charge. This ensures a
long initial gap and still tests the very first pulse of the result.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

variable {t : Test} {r : Ribbon} {i n a k : Nat} {x y v : Int}

/-- Pending lookup of a power of period m, starting after i blank blocks. -/
def Test.pending (t : Test) (m i : Nat) :=
  t.run [] ((t.board.load i).act (ray 1 (Z^(m-i)) 1))

/-- A continuation through the exit with a pure power. -/
abbrev Buys (t : Test) (k : Nat) :=
  Replays t ((Key.pay t.board).act (ray 1 (Z^k) 1))

theorem Paid.room (run : Paid t n (Z^k*v) y) (den : ¬P ∣ y) (first : ¬P ∣ v) :
    3*t.board.fee<k := by
  have nz := ray_nonzero 1 (Z^k*v) den
  have safe := run.localAt ((Key.pay t.board).nz nz)
  rw [Key.pay,Pipe.chain_act] at safe
  exact Pipe.delay_lt den (by decide : ¬P ∣ 1) first
    ((t.board.load _).back ((Pipe.drain _).nz nz) safe)

theorem pay_action (t : Test) (x y : Int) :
    SameLine ((Key.pay t.board).act (ray 1 (Z^(3*t.board.fee)*x) y))
      ((t.board.load (2*t.board.fee)).act (ray 1 x y)) :=
  Pipe.follow (Pipe.drain_ray _ _ _ _) (.refl _)

theorem Paid.power (hit : Paid t k (Z^n) 1) :
    ∃ m : Nat, 2*t.board.fee<m ∧ m+t.board.fee=n ∧
      (t.pending m (2*t.board.fee)).within k := by
  have high := Paid.room (v := 1) (k := n) (t := t) (n := k) (y := 1)
    (by rwa [mul_one]) (by decide) (by decide)
  refine ⟨n-t.board.fee,by omega,by omega,?_⟩
  have eq : Z^n=Z^(3*t.board.fee)*Z^(n-t.board.fee-2*t.board.fee) := by
    rw [← pow_add]; congr 1; omega
  rw [eq] at hit
  exact hit.transfer (pay_action t _ _)

theorem purchase (eq : n+t.board.fee=a) (space : 2*t.board.fee<n)
    (win : (t.pending n (2*t.board.fee)).succeeds) : Buys t a := by
  have same : a=3*t.board.fee+(n-2*t.board.fee) := by omega
  rw [Buys,same,pow_add]
  exact (t.same _ (pay_action t _ _)).2 win

namespace Ribbon

theorem begin (load : t.board.load=r.load)
    (hit : Hit t k [] ((t.board.load i).act (ray 1 (Z*x) y))) :
    r.Visiting t k i x (y-Z^i*(Z*x)) := by
  rw [load] at hit
  exact ⟨false,[],by simp,.inl rfl,hit.transfer (r.load_act _ _ _)⟩

theorem Visiting.skip (safe : ¬P ∣ y) (hit : r.Visiting t k i (Z^n*v) y) :
    r.Visiting t k (i+n) v y := by
  induction n generalizing i with
  | zero => simpa using hit
  | succ n ih =>
    rw [show i+n.succ=i+1+n by omega]
    exact ih (hit.advance safe (d := 0) (by rw [pow_succ']; ring) (.inl rfl))

end Ribbon
end Planar.Sieve
