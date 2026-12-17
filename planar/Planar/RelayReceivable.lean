import Planar.RelayPayments

/-!
# Search for payments on every port of the next row
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

theorem inset {a : α → Row} (p : Primrec a) :
    Primrec fun x => (unpack (a x)).inset :=
  fst.comp (snd.comp (snd.comp p))

namespace Model

variable {m : α → Rig} {a b : α → Row} {l : α → List Row} {u k : α → ℕ}
  {s : α → Seat} (h : Model m)
include h

theorem owe {x : α → Beam} (d : ℤ) (p : Primrec x) :
    Primrec fun a => Fare.owe (m a) d (x a) :=
  compose.comp p (point.comp (times.comp h.Z (const (d:ℚ))) h.Z)

theorem link (p : Primrec a) (d : ℤ) (q : Primrec b) :
    Attested fun x => Fare.Link (m x) (unpack (a x)) d (unpack (b x)) := by
  have orig : Primrec (fun z : ((α × Beam) × Beam) × Strokes => z.1.1.1) :=
    fst.comp (fst.comp fst)
  have via := h.comp orig
  have used := nat_add.comp (list_length.comp snd) ((inset q).comp orig)
  have cost := nat_add.comp via.time ((inset p).comp orig)
  have size := Primrec.eq.comp used cost
  have value := via.owe d (snd.comp fst)
  have line := Primrec.eq.comp value (via.pull snd (snd.comp (fst.comp fst)))
  have hit := (Attested.check (size.and line)).project
  exact (hit.among ((ports p).comp fst)).onList (ports q)

theorem paid_successor (g : Scale) (v : Primrec u) (book : Primrec l)
    (p : Primrec a) (d : ℤ) (t : Primrec s) (time : Primrec k) :
    Attested fun x => ∃ b ∈ (l x).map unpack, Serves g (u x) b (s x).val (k x) ∧
      Fare.Link (m x) (unpack (a x)) d b := by
  have here := serve g (v.comp fst) snd (t.comp fst) (time.comp fst)
  have line := (h.comp fst).link (p.comp fst) d snd
  exact (((Attested.check here).and line).among book).iff fun _ => by simp only [← map_any]

theorem wait (g : Scale) (v : Primrec u) (book : Primrec l) (p : Primrec a) :
    Attested fun x => ∃ b ∈ (l x).map unpack,
      Serves g (u x) b (unpack (a x)).cursor ((unpack (a x)).elapsed+1) ∧
        Fare.Link (m x) (unpack (a x)) 0 b :=
  h.paid_successor g v book p 0 (fst.comp p) (ticked p)

end Model

end Search

end

end Planar.Relay
