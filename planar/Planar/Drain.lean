import Planar.Tone

/-!
# An exact marker is required

All specialized operations after the command have a compulsory
stretch of at least one block. A marker with the same first digit
but the wrong following digits cannot pass.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

variable {A B s u d : Int} {n : Nat} {t : Test} {q : Chart}

theorem discard_unit {a b : Int} {k : Nat} (unit : ¬P ∣ a)
    (h : P^k ∣ a*b) : P^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have low := (pow_dvd_pow P (show 1≤k+1 by omega)).trans h
    rw [pow_one] at low
    obtain ⟨x,rfl⟩ := (codingPrime_isPrime.int_dvd_mul low).resolve_left unit
    rw [pow_succ',mul_left_comm, mul_dvd_mul_iff_left (by decide : P≠0)] at h
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih h)

theorem peel_scale {a b s : Int} (nz : s≠0) :
    SameLine (ray 1 a b) (ray s a (s*b)) := by
  rw [ray,wire,ray,wire]
  exact (scaled nz (by ring) (by ring)).symm

theorem Pipe.layers {r : Int} {k : Nat} (base : ¬P ∣ B) (gain : ¬P ∣ r)
    (ok : LocalAt codingPrime ((drain k).act (ray r A B))) : P^(k+1) ∣ A := by
  have eq : ray r A B=ray 1 (r*A) B := by rw [ray,wire,ray,wire,one_mul]
  rw [eq] at ok
  exact discard_unit gain (drain_dvd base ok)

private theorem deep {r h c y : Int} {k : Nat} {post : Pipe} {p : Pipe}
    (hc : ¬P ∣ c) (hr : ¬P ∣ r) (base : ¬P ∣ B) (long : 14≤k)
    (pipe : p=(Pipe.port c 0 r h hc hr).chain ((Pipe.drain k).chain post))
    (live : LocalAt codingPrime (p.act (ray 1 y B))) : Z^2 ∣ y := by
  have nz := wire_nonzero 0 1 y base
  have low : P ∣ y := by
    have alive : LocalAt codingPrime ((Pipe.drain 0).act (ray 1 y B)) := by
      rw [Pipe.drain_zero]
      exact p.back nz live
    simpa using Pipe.drain_dvd base alive
  have unit : ¬P ∣ c*B+h*y := by
    intro bad
    have m := (dvd_add_left (dvd_mul_of_dvd_right low h)).mp bad
    exact base ((codingPrime_isPrime.int_dvd_mul m).resolve_left hc)
  rw [pipe,Pipe.chain_act,Pipe.chain_act] at live
  have turn := (Pipe.port c 0 r h hc hr).congruent
      (peel_scale (s := c) (a := y) (b := B) (fun e => hc (e ▸ dvd_zero P)))
  have eq := turn.trans (Pipe.port_act hc hr y (c*B))
  have safe := (Pipe.drain k).congruent eq
  have here := LocalAt.of_sameLine live (post.nz ((Pipe.drain k).nz
    (wire_nonzero 0 r y unit))) (post.congruent safe).symm
  have raw := post.back ((Pipe.drain k).nz (wire_nonzero 0 r y unit)) here
  rw [Z,← pow_mul]
  exact (pow_dvd_pow P (by omega : 7*2≤k+1)).trans (Pipe.layers unit hr raw)

/-- Does the operation force at least one further digit deletion? -/
def Key.drains : Key → Bool
  | .zero | .one | .issue _ => false
  | _ => true

theorem Firing.sharp {a : Key} (run : Firing t n a (crest q s A B))
    (drains : a.drains) (unit : ¬P ∣ B) :
    (if a=.test then P^8 else Z^2) ∣ q.tag*B+s*A-a.tag*B := by
  let y := q.tag*B+s*A-a.tag*B
  have eq : SameLine ((a.fire t.board).act (crest q s A B))
      ((Key.action t.board a).act (ray 1 y B)) := by
    exact Pipe.follow (crest_cut (by unfold y; ring)) (.refl _)
  have nz := wire_nonzero 0 1 y unit
  have live := (run.transfer eq).localAt ((Key.action t.board a).nz nz)
  change (if a=.test then P^8 else Z^2) ∣ y
  cases a with
  | arm =>
    exact deep (c := ink) (r := ink) (h := 1) (k := 28)
      (post := Pipe.offset (.q 4)) (by decide) (by decide) unit (by decide) rfl live
  | mirror =>
    exact deep (c := ink) (r := -H) (h := -Z) (k := 28)
      (post := Pipe.offset .c) (by decide) (by decide) unit (by decide) rfl live
  | split =>
    exact deep (c := ink) (r := G) (h := 1) (k := 28)
      (post := Pipe.offset .r) (by decide) (by decide) unit (by decide) rfl live
  | pair =>
    have gap := t.board.margin false
    exact deep (c := -ink) (r := 1) (h := 1) (k := 7*t.board.fee false)
      (post := t.board.load) (by decide) (by decide) unit (by omega) rfl live
  | triple =>
    have gap := t.board.margin true
    exact deep (c := H) (r := 1) (h := 1) (k := 7*t.board.fee true)
      (post := t.board.load) (by decide) (by decide) unit (by omega) rfl live
  | test =>
    rw [Key.action,Pipe.chain_act] at live
    have here := ((Pipe.port G 0 ink (-(Z+1)) (by decide) (by decide)).chain
      (Pipe.drain 21)).back ((Pipe.drain 7).nz nz) live
    exact (pow_dvd_pow P (by decide : 8≤7+1)).trans (Pipe.drain_dvd unit here)
  | zero | one | issue => contradiction

theorem Firing.exact {a : Key} (run : Firing t n a (crest q s A B))
    (drains : a.drains) (unit : ¬P ∣ B) :
    Z ∣ q.tag*B+s*A-a.tag*B :=
  (show Z ∣ (if a=.test then P^8 else Z^2) by split <;> decide).trans (run.sharp drains unit)

theorem Firing.reject {a : Key} (run : Firing t n a (crest q s A B))
    (drains : a.drains) (unit : ¬P ∣ B) (small : Z ∣ s*A-u*B)
    (different : ¬Z ∣ q.tag+u-a.tag) : False := by
  apply different
  refine discard_unit unit ?_
  rw [show B*(q.tag+u-a.tag)=(q.tag*B+s*A-a.tag*B)-(s*A-u*B) by ring]
  exact dvd_sub (run.exact drains unit) small

end Planar.Sieve
