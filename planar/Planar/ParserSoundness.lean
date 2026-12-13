import Planar.Exclusion

/-! # Soundness of the binary parser -/

namespace Planar.Sieve.Cell
open Mortality Tape Spell
noncomputable section

/-- Everything outside the affine alphabet (including stopping) acts
only through a small interval around the origin. The two predicates carry word budgets. -/
structure Reader (l : Lens) (hit port : Nat → R → Prop) : Prop where
  safe : ∀ {n x}, hit n x → Inside x ∧ (pole ∣ x ∨ pole ∣ x-1)
  narrow : ∀ {n x}, port n x → Tight l x
  peel : ∀ {n x}, hit n x → port n x ∨ ∃ b k y, k<n ∧ hit k y ∧ x=l.letter b y

variable {l : Lens} {hit port : Nat → R → Prop}

/-- The length falls strictly when reading starts at the empty prefix. -/
def Read (l : Lens) (hit : Nat → R → Prop) (n : Nat) (v : R) (w : List Bool) :=
  ∃ k y, k≤n ∧ (w=[] → k<n) ∧ hit k y ∧
    (v=l.read zero y ∨ v=l.read one y ∨ v=l.read mark y)

private theorem descend (law : Reader l hit port) {fuel : Nat} {n : Nat}
    {d : Int} {x t : R} {w : List Bool}
    (ok : test fuel w (w.count false) (trace w)=true) (limit : w.length+fuel≤43)
    (window : Match l d t w x) (run : hit n x) :
    (w=[] ∧ port n x) ∨ Read l hit n (l.place (d+grain*t)) w := by
  induction fuel generalizing n x w with
  | zero => contradiction
  | succ fuel ih =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with (((h|h)|h)|bad)|⟨⟨early,left⟩,right⟩
    · exact .inr ⟨n,x,le_rfl,by rw [h]; intro bad; contradiction,run,.inl (h ▸ window.hit)⟩
    · exact .inr ⟨n,x,le_rfl,by rw [h]; intro bad; contradiction,run,.inr (.inl (h ▸ window.hit))⟩
    · exact .inr ⟨n,x,le_rfl,by rw [h]; intro bad; contradiction,run,.inr (.inr (h ▸ window.hit))⟩
    · exact (window.allowed bad).elim
    have both (b : Bool) :
        test fuel (w++[b]) ((w++[b]).count false) (trace (w++[b]))=true := by
      rw [next]
      cases b
      · simpa using left
      · simpa using right
    rcases law.peel run with gate|⟨b,k,y,lt,tail,rfl⟩
    · exact .inl ⟨List.isEmpty_iff.mp (early.resolve_right (window.opened (law.narrow gate))),gate⟩
    have step : (w++[b]).length+fuel ≤ 43 := by simp; omega
    have budget := both b
    have fresh : 0<fuel := Nat.pos_of_ne_zero (by rintro rfl; contradiction)
    have eq : l.place (d+grain*t)=l.read (w++[b]) y := by rw [l.read_append]; exact window.hit
    obtain ⟨hx,low⟩ := law.safe tail
    rcases ih budget step ⟨window.small,window.bounded,by omega,eq,hx,low⟩ tail with
      ⟨bad,_⟩|⟨m,z,h,_,land,out⟩
    · simp at bad
    · exact .inr ⟨m,z,h.trans lt.le,fun _ => h.trans_lt lt,land,out⟩

theorem Reader.unique (law : Reader l hit port) {n : Nat} {d : Int} {t : R}
    (small : |d|≤450) (bound : |t|≤2000) (run : hit n (l.place (d+grain*t))) :
    port n (l.place (d+grain*t)) ∨ ∃ k<n, ∃ y, hit k y ∧
      (l.place (d+grain*t)=l.read zero y ∨ l.place (d+grain*t)=l.read one y ∨
       l.place (d+grain*t)=l.read mark y) := by
  obtain ⟨hx,low⟩ := law.safe run
  have ok : test 43 [] ([].count false) (trace []) = true := closed
  rcases descend law ok (by decide) ⟨small,bound,by decide,rfl,hx,low⟩ run with
    ⟨_,gate⟩|⟨k,y,_,lt,tail,read⟩
  · exact .inl gate
  · exact .inr ⟨k,lt rfl,y,tail,read⟩

end
end Planar.Sieve.Cell
