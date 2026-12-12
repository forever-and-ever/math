import Planar.Prologue
import Planar.BoundaryLine

/-! # The first nonzero digit after payment -/

namespace Planar.Sieve
open Mortality Compiler Tape

variable {t : Test} {r : Ribbon} {i n a k : Nat} {b : Bool} {x y v : Int}

/-- Continuation at the table entrance after all charges have been paid. -/
def Test.pending (t : Test) (m : Nat) := t.run [] (t.board.load.act (ray 1 (Z^m) 1))

theorem pay_action (t : Test) (b : Bool) (x y : Int) :
    SameLine ((Key.pay t.board b).act (ray 1 (Z^(t.board.fee b)*x) y))
      (t.board.load.act (ray 1 x y)) :=
  Pipe.follow (Pipe.drain_ray _ _ _ _) (.refl _)

theorem Paid.power (hit : Paid t k b (Z^n) 1) :
    ∃ m : Nat, 0<m ∧ m+t.board.fee b=n ∧ (t.pending m).within k := by
  have high := Paid.room (v := 1) (k := n) (third := b) (t := t) (n := k) (y := 1)
    (by rwa [mul_one]) (by decide) (by decide)
  refine ⟨n-t.board.fee b,by omega,by omega,?_⟩
  have eq : Z^n=Z^(t.board.fee b)*Z^(n-t.board.fee b) := by
    rw [← pow_add,Nat.add_sub_of_le high.le]
  rw [eq] at hit
  exact hit.transfer (pay_action t b _ _)

theorem purchase (eq : n+t.board.fee b=a) (win : (t.pending n).succeeds) : Buys t b a := by
  subst a
  rw [Buys,Nat.add_comm,pow_add]
  exact (t.same _ (pay_action t b _ _)).2 win

namespace Ribbon

theorem begin (load : t.board.load=r.load) (hit : Hit t k [] (t.board.load.act (ray 1 (Z*x) y))) :
    r.Visiting t k 0 x (y-Z*x) := by
  rw [load] at hit
  exact ⟨false,[],by simp,.inl rfl,hit.transfer (r.load_act _ _)⟩

theorem Visiting.skip (safe : ¬P ∣ y) (hit : r.Visiting t k i (Z^n*v) y) :
    r.Visiting t k (i+n) v y := by
  induction n generalizing i with
  | zero => simpa using hit
  | succ n ih =>
    rw [show i+n.succ=i+1+n by omega]
    exact ih (hit.advance safe (d := 0) (by rw [pow_succ']; ring) (.inl rfl))

theorem strict (r : Ribbon) (load : t.board.load=r.load) : t.Strict := by
  intro n k v y d third lead stable nz small hit
  have first := lead.from_unit (small_unit nz (by omega))
  have high := hit.room stable.unit first
  let j := k-t.board.fee third-1
  have eq : k=t.board.fee third+(j+1) := by unfold j; omega
  rw [eq,pow_add,pow_succ',mul_assoc,mul_assoc] at hit
  have start := begin load (hit.transfer (pay_action t third _ _))
  let z := y-Z*(Z^j*v)
  have safe : ¬P ∣ z := by
    unfold z
    rw [dvd_sub_left (by exact dvd_mul_of_dvd_left (by decide : P ∣ Z) _)]
    exact stable.unit
  have low : Z ∣ v-d*z := by
    rw [show v-d*z=v-d*y+Z*(d*(Z^j*v)) by unfold z; ring]
    exact dvd_add (lead.relative stable) (dvd_mul_right _ _)
  obtain ⟨u,eqv⟩ := low
  obtain ⟨one,cell⟩ := (start.skip safe).test safe (show v=d*z+Z*u by omega) nz small
  have := r.spaced _ cell
  have := t.board.shift third
  exact ⟨one,by omega⟩

end Ribbon
end Planar.Sieve
