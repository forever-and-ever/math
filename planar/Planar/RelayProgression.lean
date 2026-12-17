import Planar.RelaySeats

/-!
# Uniform tests at an elapsed time represented by a row
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {g : Scale}

theorem dial (g : Scale) : Primrec g.dial := by
  have a : Primrec fun n : ℕ => n % 82 := nat_mod.comp Primrec.id (const 82)
  have b := nat_mod.comp Primrec.id (const (41*(6*g.stride)))
  have c := nat_min.comp Primrec.id (const (g.floor+1))
  exact Primrec.pair (fin_val_iff.mp a) (Primrec.pair (fin_val_iff.mp b) (fin_val_iff.mp c))

theorem at_time {k j u : α → ℕ} (g : Scale)
    (v : Primrec u) (a : Primrec k) (b : Primrec j) :
    PrimrecPred fun x => stamp g (u x) (k x) = stamp g (u x) (j x) := by
  have equal := Primrec.eq.comp ((dial g).comp a) ((dial g).comp b)
  have cap := nat_add.comp v (const 1)
  exact (equal.and (Primrec.eq.comp (nat_min.comp a cap) (nat_min.comp b cap))).of_eq
    fun x => by simp only [stamp,Prod.mk.injEq,Fin.mk.injEq]

theorem serve {u k : α → ℕ} {a : α → Row} {s : α → Seat}
    (g : Scale) (v : Primrec u) (p : Primrec a) (t : Primrec s) (q : Primrec k) :
    PrimrecPred fun x => Serves g (u x) (unpack (a x)) (s x).val (k x) := by
  have eq := Primrec.eq.comp (fst.comp p) t
  exact (eq.and (at_time g v (fst.comp (snd.comp p)) q)).of_eq
    fun _ => by simp only [Serves,unpack,Subtype.val_inj]

theorem strike {k : α → ℕ} {s t : α → Seat} (g : Scale)
    (p : Primrec s) (a : Primrec k) (d : ℤ) (q : Primrec t) :
    PrimrecPred fun x => Strike g (s x).val (k x) d (t x).val := by
  refine finite_observation (p.pair (((dial g).comp a).pair q)) ?_
  intro x y eq
  obtain ⟨same,step,target⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  rw [same,target]
  exact strike_eq step

theorem waiting {k : α → ℕ} {s : α → Seat} (g : Scale)
    (p : Primrec s) (a : Primrec k) :
    PrimrecPred fun x => Rest (s x).val (k x) := by
  refine finite_observation (p.pair ((dial g).comp a)) ?_
  intro x y eq
  rw [(Prod.mk.inj eq).1]
  exact rest_eq (Prod.mk.inj eq).2

end Search

end

end Planar.Relay
