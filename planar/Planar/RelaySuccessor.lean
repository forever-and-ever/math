import Planar.RelayOrdersTest

/-!
# Checking a pause against its successor row
-/

namespace Planar.Relay
open Primrec LeanWang.Kari.SignedPrimrec
open MatrixMortality ReturnHinge
open Sieve Calendar Shuttle Shuttle.Scale

noncomputable section
open Classical

namespace Search

variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

variable {u : α → ℕ} {a b : α → Row}

theorem continuation (g : Scale) (v : Primrec u) (first : Primrec a) (next : Primrec b)
    (d : ℤ) : PrimrecPred fun x =>
    (d = 0 ∧ Serves g (u x) (unpack (b x)) (unpack (a x)).cursor ((unpack (a x)).elapsed+1)) ∨
    (d ≠ 0 ∧ (unpack (b x)).cursor ≠ .band .reflection ∧
      Strike g (unpack (a x)).cursor ((unpack (a x)).elapsed+1) d (unpack (b x)).cursor ∧
      Serves g (u x) (unpack (b x)) (unpack (b x)).cursor 0) := by
  have waited := serve g v next (fst.comp first) (ticked first)
  have different : PrimrecPred fun x => (unpack (b x)).cursor ≠ .band .reflection :=
    (Primrec.eq.comp (fst.comp next) (const home)).not.of_eq fun _ => not_congr Subtype.ext_iff
  have hit := strike g (fst.comp first) (ticked first) d (fst.comp next)
  have fresh := serve g v next (fst.comp next) (const 0)
  exact ((literal (d = 0)).and waited).or ((literal (d ≠ 0)).and
    (different.and (hit.and fresh)))

theorem found {l : α → List β} {R : α × β → Prop} (p : Primrec l) (h : PrimrecPred R) :
    PrimrecPred fun x => ∃ y ∈ l x, R (x,y) :=
  anyIn (R := fun x y => R (x,y)) p h

theorem map_any {P : Docket → Prop} {l : List Row} :
    (∃ r ∈ l, P (unpack r)) ↔ ∃ a ∈ l.map unpack, P a := by
  constructor
  · rintro ⟨r,mem,yes⟩
    exact ⟨_,List.mem_map_of_mem mem,yes⟩
  · rintro ⟨a,mem,yes⟩
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,hit,yes⟩

theorem map_each {P : Docket → Prop} {l : List Row} :
    (∀ r ∈ l, P (unpack r)) ↔ ∀ a ∈ l.map unpack, P a := by
  constructor
  · intro all a mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    exact all r hit
  · exact fun all _ mem => all _ (List.mem_map_of_mem mem)

namespace Model

variable {m : α → Rig} (h : Model m)
include h

theorem after {x : α → Beam} (p : Primrec x) :
    Primrec fun a => Beam.after (m a) (x a) :=
  compose.comp p (point.comp (const 0) h.Z)

theorem before {x : α → Beam} (p : Primrec x) (d : ℤ) :
    Primrec fun a => Beam.before (m a) d (x a) :=
  compose.comp p (point.comp (times.comp h.Z (const (d:ℚ))) (times.comp h.Z h.Z))

theorem next_port {x : α → Beam} (next : Primrec b) (p : Primrec x) :
    PrimrecPred fun a => ∃ y ∈ (unpack (b a)).ports, x a = Beam.after (m a) y :=
  anyIn (ports next) (Primrec.eq.comp (p.comp fst) ((h.comp fst).after snd))

theorem continue_test {l : α → List Row} (g : Scale) (v : Primrec u)
    (rows : Primrec l) (first : Primrec a) (d : ℤ) :
    Tests fun x => ContinueAt (m x) g (u x) ((l x).map unpack) (unpack (a x)) d := by
  have past : Primrec (fun z : (α × Beam) × Row => z.1.1) := fst.comp fst
  have next := (h.comp past).next_port snd (snd.comp fst)
  have move := continuation g (v.comp past) (first.comp past) snd d
  refine (Attested.check (found (rows.comp fst) (next.and move))).iff ?_
  intro z
  simp only [ContinueAt,← map_any]

end Model

end Search

end

end Planar.Relay
