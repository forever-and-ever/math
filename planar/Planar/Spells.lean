import Planar.Assemble

/-!
# Reading guarded sequences of digits -/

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

/-- Base-p evaluation, low end first. -/
def digits : List Int → Int
  | [] => 0
  | g::gs => g+P*digits gs

/-- Install a fixed prefix on a homogeneous pair. -/
def wrap (ds : List Int) (x y : Int) := integerVector (digits ds*y+P^ds.length*x) y

theorem wrapped (ds : List Int) (x : Int) {y : Int} (hy : ¬P ∣ y) :
    Spells (wrap ds x y) ds (integerVector x y) := by
  induction ds with
  | nil => simp [wrap,digits]; exact .nil (.refl _)
  | cons g ds ih =>
    have eq : digits (g::ds)*y+P^(g::ds).length*x =
        g*y + P*(digits ds*y+P^ds.length*x) := by
      rw [digits, List.length_cons, pow_succ']; ring
    rw [wrap,eq]
    refine .cons ⟨_,_,hy,?_,.refl _⟩ ?_ ih
    · rw [add_sub_cancel_left]
      exact dvd_mul_right _ _
    · rw [Pipe.cut_act,add_sub_cancel_left]
      exact scaled (s := P) (by decide) rfl rfl

theorem digits_append (xs ys : List Int) : digits (xs++ys) = digits xs + P^xs.length*digits ys := by
  induction xs with
  | nil => simp [digits]
  | cons g gs ih => rw [List.cons_append, digits, ih, digits, List.length_cons, pow_succ']; ring

theorem wrap_append (xs ys : List Int) (x y : Int) :
    wrap (xs++ys) x y = wrap xs (digits ys*y + P^ys.length*x) y := by
  rw [wrap,digits_append,List.length_append,pow_add,wrap]
  congr 1
  ring

theorem Test.rotations {t : Test} {v w : Vec2} {l : List Bool} (data : Spells v (l.map dye) w)
    (win : (t.run [] w).succeeds) : (t.run [] v).succeeds := by
  obtain ⟨n,hit⟩ := win
  have run := hit.transfer data.drop.symm
  exact prefix_bits l v ⟨n,by simpa using extend run l⟩

end Planar.Sieve
