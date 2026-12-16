import MatrixMortality.ReturnCensus

/-!
# Exhaustion of the reset prefix

The state of the search records the physical word, the visible digits
and the exact unspent budget. Index 28 needs one more comparison to
justify the last pruning inequality; it cannot end a successful branch.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

/-- Evaluate the reset prefix from its reversed cumulative counts. -/
def spell {q : ℚ} (g : Dial q) : List ℤ → ℚ → ℚ
  | [], x => x
  | k::w, x => spell g w (g.v^(k-w.length)+q*x)

/-- Either seven completed resets with padding or an actual gate with
one of the six recorded signatures (including the aligned location). -/
def Verdict {q : ℚ} (g : Dial q) (s : Place q) (b : ℤ) (x : ℚ) (full : List ℤ) :=
  (∃ w, ordinary w = true ∧ ∃ y, x = spell g w y ∧ Land g s (b-14) y) ∨
  (∃ (w : List ℤ) (e : ℤ), ∃ n : ℕ, e+n ≤ b-2*w.length ∧
    ∃ z, g.Gate s n z ∧ x = spell g w (g.v^e*g.device.jump (g.t+g.d*z)) ∧
    ∃ h j, Dial.Face s z h j ∧ Mark ((e+w.length)::w) full h)

variable {q x y : ℚ} {s : Place q} {g : Dial q} {i k m : ℕ} {p : Jet} {lo b : ℤ}
  {ds w full rest : List ℤ}

theorem ordinary_cases (h : ordinary w = true) :
    w = [2,0,0,0,0,0,0] ∨ w = [1,0,0,0,0,0,0] ∨ w = [2,2,0,0,0,0,0] := by
  simpa only [ordinary,Bool.or_eq_true,beq_iff_eq,or_assoc] using h

theorem ordinary_length (h : ordinary w = true) : w.length = 7 := by
  rcases ordinary_cases h with rfl|rfl|rfl <;> rfl

private theorem force (a : sweep m i lo w ds p = true) (r : Roll i k full ds rest)
    (size : full.length = 5) (count : i+m = 28) (floor : -6-(i:ℤ) ≤ lo)
    (stage : w.length = i) (eq : x = spell g w y)
    (path : Route g s (m+1) (b-2*i) lo y (paint k p rest)) :
    Verdict g s b x full := by
  induction m generalizing i k lo w ds rest p y with
  | zero => exact (Bool.false_ne_true a).elim
  | succ m ih =>
    have turnUp : signed p = true := by
      rw [← signed_paint p rest r.start]
      exact path.1
    obtain ⟨j,u,bits,future,hit,id,next,start,stop⟩ :=
      r.expose size count floor path
    rw [id] at path
    obtain ⟨_,e,lower,par,restore,out⟩ := path
    have below : ∀ i < 9, paint (j+1) u future i = u i :=
      fun _ hi => paint_early _ _ (by omega)
    have ninth : i%7 ≠ 4 → paint (j+1) u future 9 = u 9 :=
      fun ne => paint_early _ _ (by have := stop ne; omega)
    by_cases done : ordinary w = true ∧ 0 ≤ e
    · have seven := (stage.symm.trans (ordinary_length done.1))
      refine .inl ⟨w,done.1,y,eq,?_⟩
      rw [seven] at restore
      exact restore done.2
    have test := pass_of_sweep a turnUp hit lower
      ((below 0 (by decide)).symm.trans par) done
    rcases out with ⟨bit,z,equation,t⟩|⟨n,budget,z,gate,equation,h,l,face,seen,last⟩
    · have lim := ninth_reset t
      rw [below 0 (by decide),below 8 (by decide)] at bit
      have nextCheck := test.1 bit fun ne => by rwa [ninth ne] at lim
      rw [shave_paint] at t
      refine ih (y := z) nextCheck next (by omega) (by omega) (by simp [stage]) ?_ ?_
      · rw [eq,equation,spell,stage,add_sub_cancel_right]
      · rw [show b-2*↑(i+1)=b-2*i-2 by push_cast; ring]
        exact t
    · have origin : Seen u e h := by
        refine ⟨(below 0 (by decide)).symm.trans par,?_,?_⟩
        · simpa only [below 0 (by decide),below 1 (by decide),below 2 (by decide),
            below 3 (by decide),below 4 (by decide),below 5 (by decide),below 6 (by decide),
            below 7 (by decide)] using seen.signs
        · simpa only [below 0 (by decide),below 8 (by decide)] using seen.equation
      have keep := test.2 h face.high origin.equation
      have check := last (by omega)
      rw [below 0 (by decide)] at check
      have mark := mark_of_exception keep origin face next.history
        (fun ne => by rwa [ninth ne] at check)
      exact .inr ⟨w,e,n,by rwa [stage],z,gate,by rw [eq,equation],h,l,face,by rwa [stage]⟩

/-- The sixth coefficient forces a bit before any later digit is inspected. -/
theorem first_bit {d : ℤ} (a : signed (paint 6 origin (d::ds)) = true) :
    d = 0 ∨ d = 1 := by
  have test := beq_iff_eq.mp (List.all_eq_true.mp a 6 (List.mem_range.mpr (by decide)))
  have coeff : paint 6 origin (d::ds) 6 = 1-2*d := by
    rw [paint,paint_early _ _ (show 6 < 6+7 by decide)]
    have base : origin 6 = 1 := by decide
    norm_num [digit,base,power]
    ring
  rw [coeff] at test
  omega

/-- The finite search applies to any exact route from the marked position. -/
theorem Route.census {d : ℤ} (len : ds.length = 4) (safe : Safe d ds)
    (path : Route g s 29 b (-6) x (paint 6 origin (d::ds))) :
    (d = 0 ∨ d = 1) ∧ Verdict g s b x (d::ds) := by
  have bit := first_bit path.1
  have hit := List.all_eq_true.mp checked d (by simpa using bit)
  have roll : Roll 0 13 (d::ds) [d] ds := ⟨rfl,safe,rfl,by decide,by decide⟩
  refine ⟨bit,force (g := g) (y := x) hit roll (by simp [len]) rfl (by decide) rfl rfl ?_⟩
  rw [Nat.cast_zero,mul_zero,sub_zero]
  rw [paint] at path
  exact path

end MatrixMortality.ReturnHinge
