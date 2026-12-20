import MatrixMortality.ClockDye

/-!
# The two shortest second passes

At zero remaining blocks the leading coefficients force depths 2 and 0.
The marks then clash. At one remaining block a change from 1 to 0 is
already incompatible with the next digit.
-/

namespace MatrixMortality.Crossed

open Jet Place

variable {R : Type} [CommRing R] {r t : R} {w : List Bool}

theorem Initial.no_one [IsDomain R] (f : Sharp r) (a : Initial r (scan r w).e 1 1) :
    False := by
  rcases cold r w with d | d | d
  · exact absurd (a.lower f d f.one) (by decide)
  · have d' : Initial r (scan r w).e 1 (-1) := by simpa [initial_iff] using d
    exact f.two (by convert a.same f d' using 1; ring)
  · have e : r ∣ (scan r w).e := by simpa using a.dvd
    exact f.one (by simpa using dvd_sub e d)

private theorem no_minus (f : Sharp r) (a : Initial r (scan r w).e 0 (-1)) :
    False := by
  have e := a.zero
  rcases tip r w with d | d
  · exact f.one (by simpa using dvd_sub e d)
  · exact f.two (by convert dvd_sub e d using 1; ring)

theorem Initial.opens (f : Sharp r) (a : Initial r (scan r w).e 0 1) :
    ∃ v, w = true :: v := by
  match w with
  | [] => exact False.elim (f.negOne (by simpa [scan] using a.zero))
  | false :: v =>
    exact False.elim (f.one (by simpa using dvd_sub (reset r v) a.zero))
  | true :: v => exact ⟨v,rfl⟩

section

variable {T : Type} [CommRing T] [IsDomain T] {s : T} {i j : ℕ}

private theorem axes (f : Sharp r) (g : Sharp s)
    (a : Initial r (scan r w).e i (-polarity false))
    (d : Initial s (scan s (dual w)).e j (-polarity true)) (sum : i+j = 3*0+2) :
    i = 2 ∧ j = 0 ∧ ∃ v, w = false :: v := by
  have hi : i ≠ 0 := by
    rintro rfl
    exact no_minus f a
  have hj : j ≠ 1 := by
    rintro rfl
    exact Initial.no_one g (by simpa [polarity] using d)
  have zj : j = 0 := by omega
  subst j
  obtain ⟨v,hv⟩ := Initial.opens g (w := dual w) (by simpa [polarity] using d)
  exact ⟨by omega,rfl,dual v,by rw [← dual_dual w,hv]; rfl⟩

end

namespace Return

variable {z h : ℚ} {b : Bool} {i j : ℕ}

theorem terminal (a : Return z h b 0 i j w) (d : Dye 0 i j z) : False := by
  obtain ⟨p,q⟩ := d.clear
  obtain ⟨e,f⟩ := a.first p q
  obtain ⟨x,y,hx,hy,_,_,ink⟩ := d.resolve_right (by omega)
  obtain ⟨u,v,c,hu,hv,m⟩ := a.mark.ink
  have s : 0 < (u : ℚ) := hu.symm ▸ a.mark.range.1
  have t : 0 < (v : ℚ) := hv.symm ▸ a.mark.range.1
  have l : Echo east.key w b 0 i x u :=
    Place.echo s (by rw [hx,hu]; exact a.hit)
  have r : Echo west.key (dual w) (!b) 0 j y v :=
    Place.echo t (by rw [hy,hv]; exact a.mirror)
  cases b
  · obtain ⟨rfl,rfl,t,rfl⟩ := axes east.sharp west.sharp e f a.sum
    change Flank east.key u c ∧ Rim west.key v c at m
    exact Echo.clash east.sharp west.sharp m.1 m.2
      ((ink rfl).imp_right And.left) l r
  · have e' : Initial east.key (scan east.key (dual (dual w))).e i (-polarity true) := by
      rw [dual_dual]
      exact e
    obtain ⟨rfl,rfl,t,ht⟩ := axes (w := dual w) west.sharp east.sharp f e'
      ((Nat.add_comm j i).trans a.sum)
    change Flank west.key v c ∧ Rim east.key u c at m
    rw [← dual_dual w,ht] at l
    rw [ht] at r
    exact Echo.clash west.sharp east.sharp m.1 m.2
      ((ink rfl).symm.imp_right And.left) r l

theorem premature (a : Return z h true 1 0 j (true :: false :: w))
    (d : Dye 1 0 j z) : False := by
  obtain ⟨x,_,hx,_,e,_⟩ := d.resolve_right (by omega)
  obtain ⟨u,_,hu,_,l,_⟩ := a.mark.seals
  have s : 0 < (u : ℚ) := hu.symm ▸ a.mark.range.1
  exact Echo.premature (w := w) east.sharp e l
    (Place.echo s (by rw [hx,hu]; exact a.hit))

end Return
end MatrixMortality.Crossed
