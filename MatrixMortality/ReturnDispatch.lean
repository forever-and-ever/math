import MatrixMortality.ReturnBit

/-!
# Only the aligned gate remains

The excluded locations in the census exhaust all exceptional stops
other than the one paid for by two toggles after five resets.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- The four possible first words with suffix budgets. -/
def Dispatch {q : ℚ} (g : Dial q) (s : Place q) (b : ℤ) (x : ℚ) :=
  (∃ w, ordinary w = true ∧ ∃ y, x = spell g w y ∧ Land g s (b-14) y) ∨
  (∃ n : ℕ, n+7 ≤ b ∧ ∃ z, g.Gate s n z ∧
    x = pre g 1 g.mask (g.data (g.base-g.gain*z)) ∧ ∃ h j, Dial.Face s z h j)

namespace Reader

variable {q x z : ℚ} {s : Place q} {g : Dial q} {T D N n : ℕ} {b h j e : ℤ}
  {ds w : List ℤ}

private theorem eliminate (a : Reader g s T D N) (len : ds.length = 5)
    (data : Bounded s D ds x) (gate : g.Gate s n z) (sig : Dial.Face s z h j)
    (expr : g.data (pack q ds x) = spell g w (g.v^e*g.device.jump (g.t+g.d*z)))
    (mark : Mark ((e+w.length)::w) ds h) : w = early ∧ e = -3 := by
  rcases mark with hit|⟨hit,rest,neg⟩|⟨hit,d,rest,eq,rfl,which⟩
  · obtain ⟨lead,rfl⟩ := List.cons.inj hit
    exact ⟨rfl,by norm_num at lead; omega⟩
  · obtain ⟨lead,rfl⟩ := List.cons.inj hit
    have t : e = -5 := by norm_num at lead; omega
    subst e
    rcases neg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · cases rest with
      | nil => simp at len
      | cons d rest =>
        have cap := data.digits d (by simp)
        have obs := a.glass.early_gap data (by simp at len; omega) expr
        exact (a.no_early gate sig cap obs).elim
    · have obs := a.glass.negative_gap data (by simp at len; omega) expr
      exact (a.glass.no_negative gate sig obs).elim
  · obtain ⟨lead,rfl⟩ := List.cons.inj hit
    have t : e = -2 := by norm_num at lead; omega
    subst e h
    have obs := a.glass.late_gap data (by simp at len; omega) expr
    rcases which with rfl|rfl|rfl
    · exact (a.no_late gate sig obs).elim
    · exact (a.glass.no_long_one gate sig obs).elim
    · exact (a.glass.no_long_two gate sig obs).elim

theorem dispatch (a : Reader g s T D N) (len : ds.length = 5)
    (data : Bounded s D ds x) (v : Verdict g s b (g.data (pack q ds x)) ds) :
    Dispatch g s b (g.data (pack q ds x)) := by
  rcases v with plain|⟨w,e,k,cost,y,gate,expr,h,j,sig,mark⟩
  · exact .inl plain
  · obtain ⟨rfl,rfl⟩ := a.eliminate len data gate sig expr mark
    have size : early.length = 5 := rfl
    rw [a.glass.fit.activate] at expr
    exact .inr ⟨k,by omega,y,gate,expr,h,j,sig⟩

end Reader
end MatrixMortality.ReturnHinge
