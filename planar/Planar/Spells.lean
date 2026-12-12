import Planar.Assemble
import Planar.Guess

/-!
# Reading a block of table digits

On the table calendar no change of coordinates can start or end
in an ordinary bit. The scan costs one step per bit.
-/

namespace Planar.Sieve
open Mortality Compiler Tape Flow

/-- A readable sequence of digits, with its residual point. -/
inductive Spells : Vec2 → List Int → Vec2 → Prop
  | nil {v w} (eq : SameLine v w) : Spells v [] w
  | cons {v w u : Vec2} {d : Int} {ds : List Int} (seen : Sees v d)
      (step : SameLine ((Pipe.cut d).act v) u) (tail : Spells u ds w) : Spells v (d::ds) w

namespace Spells
variable {v w u : Vec2} {xs ys : List Int}

theorem append (a : Spells v xs w) (b : Spells w ys u) : Spells v (xs++ys) u := by
  induction a with
  | nil eq =>
    cases b with
    | nil eq' => exact .nil (eq.trans eq')
    | cons s step rest => exact .cons (s.same eq) ((Pipe.congruent _ eq).trans step) rest
  | cons seen step _ ih => exact .cons seen step (ih b)

theorem head {d : Int} (a : Spells v (d::xs) w) : Sees v d := by
  cases a with
  | cons seen => exact seen

theorem read (a : Spells v xs w) (f : Pipe) :
    SameLine ((Pipe.read xs f).act v) (f.act w) := by
  induction a with
  | nil eq => exact Pipe.congruent _ eq
  | cons _ step _ ih => exact Pipe.follow step ih

/-- Split a readable word at a prescribed position. -/
theorem cut (h : Spells v (xs++ys) w) : ∃ u, Spells v xs u ∧ Spells u ys w := by
  induction xs generalizing v with
  | nil => exact ⟨_,.nil (.refl _),h⟩
  | cons d ds ih =>
    cases h with
    | cons seen step tail =>
      obtain ⟨u,first,last⟩ := ih tail
      exact ⟨u,.cons seen step first,last⟩

end Spells

theorem Spells.drop {l : List Bool} {v w : Vec2} (h : Spells v (l.map dye) w) :
    SameLine (readBits l v) w := by
  have eq := h.read (Pipe.drain 0)
  rwa [read_action,Pipe.drain_zero,Pipe.drain_zero] at eq

namespace Chart

/-- All bits in this segment are allowed table entries. -/
def segment (i : Phase) : List Bool → Bool
  | [] => true
  | b::l => table.allows i b && segment (ahead i 1) l

theorem ordinary_table (i : Phase) (b : Bool) (yes : table.allows i b) :
    table.Only i (if b then 1 else 0) [Key.bit b] := by
  have checked : ∀ j : Phase, ∀ d : Bool, table.allows j d →
      table.Only j (if d then 1 else 0) [Key.bit d] := by decide
  exact checked i b yes

end Chart

namespace Test
variable {v w : Vec2} {l h : List Bool} {i : Phase} {t : Test} {n : Nat}

theorem sweep (code : Chart.segment i l) (data : Spells v (l.map dye) w)
    (start : Chart.table.Seen i h) (hit : Hit t n h v) :
    ∃ k, k+l.length≤n ∧ Chart.table.Seen (ahead i l.length) (h++l) ∧ Hit t k (h++l) w := by
  induction l generalizing i n v h with
  | nil =>
    rw [List.length_nil,ahead_zero,List.append_nil]
    exact ⟨n,le_rfl,start,hit.transfer data.drop⟩
  | cons b l ih =>
    rw [Chart.segment,Bool.and_eq_true] at code
    cases data with
    | cons seen step tail =>
      have digit : Reads v (if b then 1 else 0) := by
        refine ⟨?_,by split <;> decide,by split <;> decide⟩
        simpa [dye] using seen
      obtain ⟨a,mem,m,lt,go⟩ := hit.options start digit (Chart.ordinary_table i b code.1)
      obtain rfl : a=Key.bit b := List.mem_singleton.mp mem
      rw [Key.bit_record,Key.bit_act] at go
      obtain ⟨k,le,finish,run⟩ := ih code.2 tail (start.push code.1) (go.transfer step)
      rw [List.length_cons,Nat.add_comm l.length 1,← ahead_add]
      simp only [List.append_assoc,List.cons_append,List.nil_append] at finish run
      exact ⟨k,by omega,finish,run⟩

theorem rotations (data : Spells v (l.map dye) w)
    (win : (t.run [] w).succeeds) : (t.run [] v).succeeds := by
  obtain ⟨n,hit⟩ := win
  have run := hit.transfer data.drop.symm
  exact prefix_bits l v ⟨n,by simpa using extend run l⟩

end Test
end Planar.Sieve
