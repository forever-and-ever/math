import MatrixMortality.ClockMark

/-!
# Reading the second pass

Keep the small denominator left by the first pass. The new displacement
has a factor of the square of the three-term sum. Depths count from one
power of the local parameter, so their sum is three times the number of
remaining blocks plus two.
-/

namespace MatrixMortality.Crossed

open Place Jet

variable {t h : ℚ} {b : Bool} {n i j : ℕ} {w : List Bool}

/-- Address after a reciprocal, allowing the two depths to move independently. -/
def address (r t h : ℚ) (b : Bool) (n i : ℕ) :=
  t+polarity b*tri r^2*span r^n/(r^(i+1)*h)

theorem address_flip (t h : ℚ) (b : Bool) (hh : 0 < h) (sum : i+j = 3*n+2) :
    1-address rate t h b n i = address rate⁻¹ (1-t) h (!b) n j := by
  have rev : span rate⁻¹ = span rate/rate^3 := by norm_num [span, tri, rate]
  have rev' : tri rate⁻¹ = tri rate/rate^2 := by norm_num [tri, rate]
  have eq : rate^(i+1)*rate^(j+1) = (rate^3)^n * rate^4 := by
    rw [← pow_mul, ← pow_add, ← pow_add, show i+1+(j+1) = 3*n+4 by omega]
  have hr := rate_pos
  rw [address,address,flip,rev,rev',div_pow _ _ n,inv_pow]
  field_simp
  linear_combination polarity b*tri rate^2*span rate^n*eq

namespace Place

/-- An address whose bias becomes integral when scaled by the depth. -/
def Clear (f : Place) (i : ℕ) (t : ℚ) := ∃ x : f.ring, (x : ℚ) = f.r^i*t

variable {f : Place} {k : f.ring}

private theorem equation {x : f.ring} (hx : (x : ℚ) = f.r^i*t) (hk : 0 < (k : ℚ))
    (a : Reads f.r w (address f.r t k b n i)) :
    f.key^i*((1+f.key+f.key^2)*k*(scan f.key w).d) +
    (polarity b*(1+f.key+f.key^2)^2*summit f.key^n+
      f.key*k*(x+f.key^i*f.key^2))*(scan f.key w).e = 0 := by
  refine Subtype.ext ?_
  have hv : ((polarity b : f.ring) : ℚ) = polarity b := by cases b <;> simp [polarity]
  simp only [summit]
  push_cast
  rw [hv,hx]
  have hs := f.lift w
  have hr := f.pos
  have eq := a
  unfold Reads address span tri at eq
  field_simp at eq
  refine mul_left_cancel₀ hr.ne' ?_
  rw [show (f.key : ℚ) = f.r from rfl]
  linear_combination ↑(scan f.key w).d*eq -
    (f.r^(i+1)*k*(t+f.r^2)+polarity b*(1+f.r+f.r^2)^2*(1+f.r+f.r^2+f.r^3)^n)*hs

theorem echo {x : f.ring} (hk : 0 < (k : ℚ))
    (a : Reads f.r w (address f.r x k b n i)) : Echo f.key w b n i x k := by
  have hx : ((f.key^i*x : f.ring) : ℚ) = f.r^i*(x : ℚ) := by push_cast; rfl
  unfold Echo
  linear_combination equation hx hk a

theorem first (ht : f.Clear i t) (hk : 0 < (k : ℚ)) (d : f.key ∣ k-1)
    (a : Reads f.r w (address f.r t k b n i)) :
    Initial f.key (scan f.key w).e i (-polarity b) := by
  obtain ⟨v,hv⟩ := d
  obtain ⟨x,hx⟩ := ht
  obtain ⟨u,hu⟩ := ridge f.key n
  obtain ⟨z,hz⟩ := den f.key w
  let r := f.key
  have ek : k = 1+r*v := by linear_combination hv
  have front : r ∣ (1+r+r^2)*k*(scan r w).d-1 := by
    rw [ek,hz]
    stripTerms
  have back : r ∣ polarity b*(1+r+r^2)^2*summit r^n+r*k*(x+r^i*r^2)-polarity b := by
    refine ⟨polarity b*((1+r)*(2+r+r^2)+(1+r+r^2)^2*u)+k*(x+r^i*r^2),?_⟩
    rw [hu]
    ring
  obtain ⟨p,hp⟩ := front
  obtain ⟨q,hq⟩ := back
  have eq := equation hx hk a
  refine f.sharp.leading (a := p) (z := q) ?_
  rw [add_comm 1, ← eq_add_of_sub_eq hp, add_comm (polarity b), ← eq_add_of_sub_eq hq]
  exact eq

end Place

theorem Mark.seals (a : Mark b h) :
    ∃ (x : east.ring) (y : west.ring), (x : ℚ) = h ∧ (y : ℚ) = h ∧
      (east.key^2 ∣ x-1 ∨ east.key^2 ∣ x-(1-east.key)) ∧
      (west.key^2 ∣ y-1 ∨ west.key^2 ∣ y-(1-west.key)) := by
  obtain ⟨x,y,c,hx,hy,d⟩ := a.ink
  refine ⟨x,y,hx,hy,?_⟩
  cases b
  · change Flank east.key x c ∧ Rim west.key y c at d
    refine ⟨?_,.inl d.2.flat⟩
    cases c
    · exact .inl (by simpa using d.1.slope)
    · exact .inr (by simpa using d.1.slope)
  · change Flank west.key y c ∧ Rim east.key x c at d
    refine ⟨.inl d.2.flat,?_⟩
    cases c
    · exact .inl (by simpa using d.1.slope)
    · exact .inr (by simpa using d.1.slope)

private theorem sealed_unit {R : Type} [CommRing R] {r x : R}
    (a : r^2 ∣ x-1 ∨ r^2 ∣ x-(1-r)) : r ∣ x-1 := by
  rcases a with ⟨v,hv⟩ | ⟨v,hv⟩
  · exact ⟨r*v,by linear_combination hv⟩
  · exact ⟨r*v-1,by linear_combination hv⟩

/-- The sign after the remaining blocks, read in the peeling direction. -/
def shade : ℕ → Bool → Bool
  | 0, b => b
  | n+1, b => shade n (!b)

/-- A finite candidate on a return pass. -/
structure Return (t h : ℚ) (b : Bool) (n i j : ℕ) (w : List Bool) : Prop where
  range : -1 ≤ t ∧ t ≤ 3
  mark : Mark (shade n b) h
  sum : i+j = 3*n+2
  hit : Reads rate w (address rate t h b n i)

theorem Return.mirror (a : Return t h b n i j w) :
    Reads west.r (dual w) (address west.r (1-t) h (!b) n j) := by
  have d := a.hit.dual_view
  rw [address_flip _ _ _ a.mark.range.1 a.sum] at d
  exact d

theorem Return.first (a : Return t h b n i j w) (p : east.Clear i t)
    (q : west.Clear j (1-t)) :
    Initial east.key (scan east.key w).e i (-polarity b) ∧
    Initial west.key (scan west.key (dual w)).e j (-polarity (!b)) := by
  obtain ⟨x,y,hx,hy,d,e⟩ := a.mark.seals
  have hx' : 0 < (x : ℚ) := hx.symm ▸ a.mark.range.1
  have hy' : 0 < (y : ℚ) := hy.symm ▸ a.mark.range.1
  exact ⟨Place.first p hx' (sealed_unit d) (by rw [hx]; exact a.hit),
    Place.first q hy' (sealed_unit e) (by rw [hy]; exact a.mirror)⟩

end MatrixMortality.Crossed
