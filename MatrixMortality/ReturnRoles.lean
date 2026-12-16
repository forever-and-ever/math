import MatrixMortality.ReturnMismatch

/-!
# Which type of gate can supply a signature?

The endpoint, the reflection and the later waits have distinct
obligations. Even when the last two start with the same constant,
neither can supply the exact center to precision eight.
-/

namespace MatrixMortality.ReturnHinge

variable {q x z : ℚ} {s : Place q} {g : Dial q} {T D n : ℕ} {h j e : ℤ}

theorem Clear.same {p : ℕ} (c : Clear s p) {a b : ℤ} (lim : (a-b).natAbs < p)
    (left : Reads s 1 x (a/2)) (right : Reads s 1 x (b/2)) : a = b := by
  have eq := left.symm.trans right
  have lead := (eq.sub (Reads.exact_of right.ref)).mul
    (Reads.exact_of (show (2:ℚ) ∈ s.ring by simp))
  have line : ((a:ℚ)/2-b/2)*2 = ↑(a-b) := by push_cast; ring
  rw [line,sub_self,zero_mul] at lead
  exact sub_eq_zero.mp (c.erase lim lead)

/-- Exact continuation through a reflection. -/
def Reflected (g : Dial q) (s : Place q) (n : ℕ) (z : ℚ) :=
  ∃ k x, n = k+1 ∧ x ≠ 0 ∧ z = 1+(g.device.delta-x) ∧
    g.Trail s k (g.t+g.d*(1-1/x))

namespace Glass

theorem roles (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z h j) :
    (h = 4 ∧ z = 1-1/g.edge ∧ n = 0) ∨
      (h ≠ 4 ∧ Reflected g s n z) ∨ (h = 2 ∧ Fault s (z-1)) := by
  have lim := sig.high
  cases gate with
  | stop =>
    have inv := a.fit.tuned.edgeInv.lower (show 1 ≤ 8 by decide)
    have eq : Reads s 1 (1-1/g.edge) ((4:ℤ)/2) := by
      rw [one_div]
      exact (Reads.one.sub inv).alter (by norm_num)
    exact .inl ⟨a.clear.same (by omega) sig.leading eq,rfl,rfl⟩
  | @reflect k x nz tail =>
    obtain ⟨i,j,ne,other⟩ := Dial.reflect_face a.fit nz tail
    have high := other.high
    have same := a.clear.same (by omega) sig.leading other.leading
    exact .inr (.inl ⟨same ▸ ne,k,x,rfl,nz,rfl,tail⟩)
  | late _ _ fault _ =>
    have val : Reads s 1 (1+_) ((2:ℤ)/2) :=
      (Reads.one.add (fault.hidden.lower (by decide))).alter (by norm_num)
    exact .inr (.inr ⟨a.clear.same (by omega) sig.leading val,by
      rw [add_sub_cancel_left]; exact fault⟩)

theorem reflects (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 0 j) :
    Reflected g s n z := by
  rcases a.roles gate sig with ⟨bad,_⟩|⟨_,yes⟩|⟨bad,_⟩
  · contradiction
  · exact yes
  · contradiction

theorem endpoint (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 4 j) :
    z = 1-1/g.edge ∧ n = 0 := by
  rcases a.roles gate sig with ⟨_,yes⟩|⟨bad,_⟩|⟨bad,_⟩
  · exact yes
  · exact (bad rfl).elim
  · contradiction

theorem off_center (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 2 j) :
    ¬ Reads s 8 (z-1) 0 := by
  rcases a.roles gate sig with ⟨bad,_⟩|⟨_,k,x,_,nz,rfl,tail⟩|⟨_,fault⟩
  · contradiction
  · intro low
    have mem := (tail.inside a.fit.window).2.integral
    have eq : g.t+g.d-(g.t+g.d*(1-1/x))=g.d/x := by ring
    have diff : g.t+g.d-(g.t+g.d*(1-1/x)) ≠ 0 := by
      rw [eq]; exact div_ne_zero a.fit.dpos.ne' nz
    have same : g.d/(g.t+g.d-(g.t+g.d*(1-1/x)))=x := by
      rw [eq]; field_simp [a.fit.dpos.ne']
    refine a.fit.mouth.distance a.fit.sign.ne mem diff ?_
    rw [same]
    have test := (a.fit.tuned.offset.sub low).lower (show 7 ≤ 8 by decide)
    rw [show g.device.delta-(1+(g.device.delta-x)-1)=x by ring,sub_zero] at test
    exact test
  · exact fault.visible a.fit.sign.ne

end Glass
end MatrixMortality.ReturnHinge
