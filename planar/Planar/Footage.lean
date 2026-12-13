import Planar.Words

/-! # Macros really are the first three alternatives -/

namespace Planar.Prism.Machine
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} {m : Machine V} {z : Goal V} {n : Nat} {x : R}

theorem Hit.weaken {k : Nat} (run : m.Hit z k x) (le : k≤n) : m.Hit z n x := by
  cases run with
  | done => exact .done
  | bit b lt tail => exact .bit b (lt.trans_le le) tail
  | cut lt tail => exact .cut (lt.trans_le le) tail

/-- The word problem at a bit boundary. -/
def Read (m : Machine V) (z : Goal V) (n : Nat) (x : R) :=
  m.Hit z n (m.graph.lens.place x)

/-- Success with no specified budget. -/
def Win (m : Machine V) (z : Goal V) (x : R) := ∃ n, m.Read z n x

theorem Port.header (p : m.Port z n (m.graph.lens.place x)) :
    m.graph.Header z.state x ∨ m.graph.Header m.src x := by
  rcases p with endAt|⟨_,_,_,_,eq⟩
  · have same : x=m.graph.state z.state z.x :=
      mul_left_cancel₀ m.graph.lens.scale_pos.ne' (add_left_cancel endAt)
    exact .inl (same.symm ▸ m.graph.header z.state z.x)
  · exact .inr (m.graph.special eq)

theorem Port.quiet (p : m.Port z n (m.graph.lens.place x)) :
    grain^m.graph.hall ∣ x := p.header.elim Graph.Header.quiet Graph.Header.quiet

theorem Read.inspect {d : Int} (small : |d|≤450) (bounded : |x|≤2000)
    (run : m.Read z n (d+grain*x)) :
    m.Port z n (m.graph.lens.place (d+grain*x)) ∨
    (Bit d ∧ ∃ k<n, m.Read z k x) ∨ (d=0 ∧ ∃ k<n, m.Read z k (x+m.graph.lens.pen)) := by
  rcases (m.reader z).unique small bounded run with special|⟨k,lt,y,tail,eq⟩
  · exact .inl special
  rcases m.graph.lens.peel small eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inr (.inl ⟨.inl rfl,k,lt,tail⟩)
  · exact .inr (.inl ⟨.inr rfl,k,lt,tail⟩)
  · exact .inr (.inr ⟨rfl,k,lt,tail⟩)

theorem Read.weaken {k : Nat} (run : m.Read z k x) (le : k≤n) : m.Read z n x :=
  Hit.weaken run le

private theorem stack (w : List Bool) (hit : m.Hit z n x) :
    ∃ k, m.Hit z k (m.graph.lens.read w x) := by
  induction w with
  | nil => exact ⟨n,hit⟩
  | cons b w ih =>
    obtain ⟨k,tail⟩ := ih
    exact ⟨k+1,.bit b (Nat.lt_succ_self k) tail⟩

theorem Win.bit {d : Int} (b : Bit d) (win : m.Win z x) : m.Win z (d+grain*x) := by
  obtain ⟨_,hit⟩ := win
  rcases b with rfl|rfl
  · simpa only [Win,Read,Lens.print_zero,Int.cast_zero,zero_add] using stack Spell.zero hit
  · simpa only [Win,Read,Lens.print_one,Int.cast_one] using stack Spell.one hit

theorem Win.mark (win : m.Win z (x+m.graph.lens.pen)) : m.Win z (grain*x) := by
  obtain ⟨_,hit⟩ := win
  simpa only [Win,Read,Lens.print_mark] using stack Spell.mark hit

end
end Planar.Prism.Machine
