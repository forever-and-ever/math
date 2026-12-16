import MatrixMortality.ReturnRoles

/-!
# Eliminating the five off-center signatures

The two constant-one cases fail in the signs or in the local error.
The sole constant-two case is not the endpoint. A zero constant
would leave an actual shorter path at one of the trapped windows.
-/

namespace MatrixMortality.ReturnHinge

open ReturnSpelling

variable {q x z : ℚ} {s : Place q} {g : Dial q} {T D n N : ℕ} {e h j d : ℤ}
  {ds : List ℤ}

namespace Glass

theorem beam (a : Glass g s T D) (e : ℤ) (le : (e-3).natAbs ≤ 8) :
    Pane s (stock T D) 4 13 (lever g e) (blend (ReturnSpelling.power (e-3)) weightRow) := by
  have v := (a.power _ le).lower a.fit.small (show 13 ≤ 37 by decide)
  exact (v.mul a.width a.fit.small (by decide)).next (by decide)

private theorem quiet (a : Glass g s T D) (fault : Fault s (z-1)) (le : (e-3).natAbs ≤ 8) :
    Reads s 3 (gap g e z) 0 := by
  have val := (a.beam e le).film.integral
  have low := (a.fit.tuned.offset.lower (show 3 ≤ 8 by decide)).sub
    (fault.hidden.lower (by decide))
  rw [show g.device.delta-(z-1) = 1+g.device.delta-z by ring] at low
  exact ((Reads.exact_of val).mul low).alter (by ring)

theorem no_negative (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 2 j)
    (obs : Pane s (stock T D) 22 3 (gap g (-5) z) (row [0,-2,2])) : False := by
  rcases a.roles gate sig with ⟨bad,_⟩|⟨_,_,_,_,nz,rfl,t⟩|⟨_,fault⟩
  · contradiction
  · exact a.refuse_short nz (t.inside a.fit.window).2 obs
  · have v := (obs.lower a.fit.small (show 2 ≤ 3 by decide)).film.read
    have line := v.alter (b := q^1*(-2)) (by norm_num [ink,skip,row])
    exact line.separate (n := 1) a.fit.sign.ne (by norm_num)
      (by simpa using s.ring.neg_mem s.half) ((a.quiet fault (by decide)).lower (by decide))

private theorem fail_ten (a : Glass g s T D) (obs : Reads s 3 x (q^2*10)) :
    ¬ Reads s 3 x 0 :=
  obs.separate (n := 2) a.fit.sign.ne (by norm_num)
    (by simpa using a.clear 10 (by decide) (by change 10 < _; omega))

theorem no_long_one (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 2 j)
    (obs : Pane s (stock T D) 22 4 (gap g (-2) z) (lateRow 1)) : False := by
  rcases a.roles gate sig with ⟨bad,_⟩|⟨_,_,_,_,nz,rfl,t⟩|⟨_,fault⟩
  · contradiction
  · exact a.refuse_long nz (t.inside a.fit.window).2 obs
  · have v := (obs.lower a.fit.small (show 3 ≤ 4 by decide)).film.read
    exact a.fail_ten (v.alter (by norm_num [ink,skip,row,lateRow,spike]; ring))
      (a.quiet fault (by decide))

theorem no_long_two (a : Glass g s T D) (gate : g.Gate s n z) (sig : Dial.Face s z 4 j)
    (obs : Pane s (stock T D) 22 4 (gap g (-2) z) (lateRow 2)) : False := by
  obtain ⟨rfl,_⟩ := a.endpoint gate sig
  have v := (obs.lower a.fit.small (show 3 ≤ 4 by decide)).film.read
  have line := ((a.beam (-2) (by decide)).lower a.fit.small
    (show 3 ≤ 13 by decide)).film.read.alter (b := -2)
    (by norm_num [ink,skip,blend,ReturnSpelling.power,row,weightRow])
  have edge := line.mul (a.fit.edgeAt.lower (by decide))
  have eq : gap g (-2) (1-1/g.edge) = lever g (-2)*g.edge := by
    change lever g (-2)*(1+(g.edge-1/g.edge)-(1-1/g.edge))=_
    ring
  rw [eq] at v
  have u := (v.symm.trans edge)
  have baseline := Reads.exact_of (s := s) (n := 3) (show (2:ℚ) ∈ s.ring by simp)
  have test := u.sub baseline
  have ref := test.alter (b := 0) (by norm_num)
  rw [show ink q 3 (lateRow 2)-2=q^2*10 by norm_num [ink,row,skip,lateRow,spike]; ring] at ref
  exact a.fail_ten (Reads.exact_of ref.integral) ref

end Glass

/-- The three finite comparison budgets needed at a reading position. -/
structure Reader {q : ℚ} (g : Dial q) (s : Place q) (T D N : ℕ) : Prop where
  /-- Entrance tests and low coefficients. -/
  glass : Glass g s T D
  /-- Original word. -/
  census : Ready g s T N (initial T D) 29
  /-- Short preimage. -/
  short : Ready g s T N (mass (stock T D) 27) 11
  /-- Long preimage. -/
  long : Ready g s T N (mass (stock T D) 27) 2
  /-- Bound at the denominator before quotient extraction. -/
  sharp : |q| * mass (stock T D) 22 ≤ 1/4

namespace Reader

theorem no_early (a : Reader g s T D N) (gate : g.Gate s n z) (sig : Dial.Face s z 0 j)
    (hd : d.natAbs ≤ D)
    (obs : Pane s (stock T D) 22 13 (gap g (-5) z) (earlyRow d)) : False := by
  obtain ⟨k,y,_,nz,rfl,tail⟩ := a.glass.reflects gate sig
  have image := a.glass.short_window hd nz obs a.sharp
  have run := Dial.peel a.glass.fit tail 0
  rw [zpow_zero,one_mul] at run
  exact (a.short.read image.film (by decide) (by decide) run).short_empty

theorem no_late (a : Reader g s T D N) (gate : g.Gate s n z) (sig : Dial.Face s z 0 j)
    (obs : Pane s (stock T D) 22 4 (gap g (-2) z) (lateRow 0)) : False := by
  obtain ⟨k,y,_,nz,rfl,tail⟩ := a.glass.reflects gate sig
  have image := a.glass.long_window nz obs a.sharp
  have run := Dial.peel a.glass.fit tail 0
  rw [zpow_zero,one_mul] at run
  exact (a.long.read image.film (by decide) (by decide) run).long_empty

end Reader
end MatrixMortality.ReturnHinge
