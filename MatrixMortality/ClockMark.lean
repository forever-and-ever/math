import MatrixMortality.ClockLanguage
import MatrixMortality.ClockResidues

/-!
# The mark of a written register

At each observer the first digits of a written register remember its
last block. At the other observer the complementary register remembers
the opposite block. This ties the two tests at the last column together.
-/

namespace MatrixMortality.Crossed

open Place Jet

/-- Registers written from zero by finitely many blocks. -/
inductive Code : ℚ → Prop
  | zero : Code 0
  | ash {t : ℚ} : Code t → Code (Crossed.ash t)
  | birch {t : ℚ} : Code t → Code (Crossed.birch t)

variable {t h : ℚ} {b : Bool}

theorem Code.one : Code 1 := by simpa [Crossed.ash] using Code.zero.ash

theorem Code.write (a : Code t) (p : List Bool) : Code (Crossed.write p t) := by
  induction p generalizing t with
  | nil => exact a
  | cons bit p ih =>
    cases bit
    · exact ih a.ash
    · exact ih a.birch

theorem Code.valid (a : Code t) : Admissible t := by
  induction a with
  | zero => exact .zero
  | ash _ ih => exact ih.ash
  | birch _ ih => exact ih.birch

/-- Shape of the displacement denominator at the end of the second pass. -/
structure Mark (b : Bool) (h : ℚ) : Prop where
  range : 0 < h ∧ h ≤ 21/20
  ink : ∃ (x : east.ring) (y : west.ring), (x : ℚ) = h ∧ (y : ℚ) = h ∧
    if b then Ink west.key y east.key x else Ink east.key x west.key y

section Digits

variable {R : Type} [CommRing R] {r x z : R}

/-- Possible low digits; the true tag means residue zero. -/
def Trace (r x : R) (c : Bool) : Prop :=
  if c then r^2 ∣ x ∨ ∃ m, (m = 1 ∨ m = 2) ∧ r^3 ∣ x-(r-m*r^2)
  else r^2 ∣ x-1

private theorem Trace.left (r x z : R) : Trace r (1-r^2*z*x) false :=
  ⟨-z*x, by ring⟩

private theorem Trace.right (a : Trace r x b) (hz : z = 1-r+r^4*z) :
    Trace r (r*z*(1-x)) true := by
  change r^2 ∣ _ ∨ _
  cases b
  · obtain ⟨v,hv⟩ := a
    exact .inl ⟨-r*z*v, by linear_combination -r*z*hv⟩
  · change r^2 ∣ x ∨ _ at a
    rcases a with ⟨v,hv⟩ | ⟨m,_,v,hv⟩
    · refine .inr ⟨1,.inl rfl,?_⟩
      rw [hz,hv]
      stripTerms
    · refine .inr ⟨2,.inr rfl,?_⟩
      rw [hz,eq_add_of_sub_eq hv]
      stripTerms

variable {u y : R} {c : Bool}

private theorem Trace.second (a : Trace r x true) :
    ∃ d, (d = 0 ∨ d = 1) ∧ r^2 ∣ x-d*r := by
  change r^2 ∣ x ∨ _ at a
  rcases a with a | ⟨m,_,v,hv⟩
  · exact ⟨0,.inl rfl,by simpa using a⟩
  · exact ⟨1,.inr rfl,r*v-m,by linear_combination hv⟩

theorem Trace.first (a : Trace r x true) : r ∣ x := by
  obtain ⟨d,_,v,hv⟩ := a.second
  exact ⟨r*v+d,by linear_combination hv⟩

private def split (r z x y u : R) := (1-r^2*z*x-r*z*(1-y))*u

private theorem unmask {n : ℕ} {a z : R} (hu : r^4 ∣ u-1) (hn : n ≤ 4)
    (e : r^n ∣ a-z) : r^n ∣ a*u-z := by
  obtain ⟨k,hk⟩ := (pow_dvd_pow r hn).trans hu
  obtain ⟨v,hv⟩ := e
  exact ⟨a*k+v,by linear_combination a*hk+hv⟩

private theorem Trace.slope (d : Trace r y c) (hz : z = 1-r+r^4*z) (hu : r^4 ∣ u-1) (x : R) :
    r^2 ∣ split r z x y u-(1-(if c then 1 else 0)*r) := by
  unfold split
  refine unmask hu (by decide) ?_
  rw [hz]
  cases c
  · obtain ⟨k,hk⟩ := d
    simp only [Bool.false_eq_true, ↓reduceIte, eq_add_of_sub_eq hk]
    stripTerms
  · obtain ⟨k,hk⟩ := d.first
    simp only [↓reduceIte,hk]
    stripTerms

private theorem Trace.flank (a : Trace r x true) (d : Trace r y c) (hz : z = 1-r+r^4*z)
    (hu : r^4 ∣ u-1) : Flank r (split r z x y u) c := by
  obtain ⟨δ,hδ,k,hk⟩ := a.second
  unfold split
  rw [eq_add_of_sub_eq hk,hz]
  cases c
  · obtain ⟨l,hl⟩ := d
    change r^3 ∣ _
    refine unmask hu (by decide) ?_
    rw [eq_add_of_sub_eq hl]
    stripTerms
  · change r^3 ∣ _ ∨ _
    change r^2 ∣ y ∨ _ at d
    rcases d with ⟨l,hl⟩ | ⟨m,hm,l,hl⟩
    · left
      refine unmask hu (by decide) ?_
      rw [hl]
      stripTerms
    · refine .inr ⟨m+1+δ,?_,?_⟩
      · rcases hm with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
      · refine unmask hu (by decide) ?_
        rw [eq_add_of_sub_eq hl]
        stripTerms

private theorem Trace.rim (a : Trace r y false) (d : Trace r x (!c)) (hz : z = 1-r+r^4*z)
    (hu : r^4 ∣ u-1) : Rim r (split r z x y u) c := by
  obtain ⟨k,hk⟩ := a
  unfold Rim split
  refine unmask hu (by decide) ?_
  rw [eq_add_of_sub_eq hk,hz]
  cases c
  · obtain ⟨l,hl⟩ := Trace.first d
    simp only [Bool.false_eq_true, ↓reduceIte, hl]
    stripTerms
  · obtain ⟨l,hl⟩ := d
    simp only [↓reduceIte, eq_add_of_sub_eq hl]
    stripTerms

private theorem Trace.ink {T : Type} [CommRing T] {s f g w v : T}
    (ax : Trace r x b) (af : Trace s f (!b)) (ay : Trace r y c) (ag : Trace s g (!c))
    (hz : z = 1-r+r^4*z) (hw : w = 1-s+s^4*w) (hu : r^4 ∣ u-1) (hv : s^4 ∣ v-1) :
    Ink r (split r z x y u) s (split s w g f v) := by
  cases b
  · refine .inr ⟨?_,by simpa using af.slope hw hv g⟩
    cases c
    · exact .inl (by simpa using ay.slope hz hu x)
    · exact .inr (by simpa using ay.slope hz hu x)
  · exact .inl ⟨c,ax.flank ay hz hu,Trace.rim af ag hw hv⟩

end Digits

/-- The inverse of the four-term sum at a place. -/
private def quill (f : Place) : f.ring := ⟨1/span f.r, f.unit⟩

private theorem sharpen (f : Place) :
    quill f = 1-f.key+f.key^4*quill f := by
  refine Subtype.ext ?_
  push_cast
  have hr := f.pos
  unfold quill key span tri
  simp only
  field_simp
  ring

/-- A bias in the unit interval with compatible low digits at the two places. -/
structure Painted (t : ℚ) : Prop where
  range : 0 ≤ t ∧ t ≤ 1
  digits : ∃ (x : east.ring) (y : west.ring) (c : Bool), (x : ℚ) = t ∧ (y : ℚ) = 1-t ∧
    Trace east.key x c ∧ Trace west.key y (!c)

theorem Code.painted (a : Code t) : Painted t := by
  refine ⟨a.valid.range,?_⟩
  induction a with
  | zero =>
    exact ⟨0,1,true,rfl,by simp,.inl (dvd_zero _),by
      change _ ∣ (1 : west.ring)-1
      simp⟩
  | ash _ ih =>
    obtain ⟨x,y,c,hx,hy,_,a⟩ := ih
    refine ⟨_,_,false,?_,?_,Trace.left _ x (quill east),a.right (sharpen west)⟩
    · push_cast
      rw [hx]
      unfold key quill Crossed.ash
      simp only
      change 1-rate^2*(1/span rate)*_ = _
      ring
    · push_cast
      rw [hy]
      norm_num [key, quill, Crossed.ash, west, rate, span, tri]
  | birch _ ih =>
    obtain ⟨x,y,c,hx,hy,a,_⟩ := ih
    refine ⟨_,_,true,?_,?_,a.right (sharpen east),Trace.left _ y (quill west)⟩
    · push_cast
      rw [hx]
      unfold key quill Crossed.birch
      simp only
      change rate*(1/span rate)*(1-_) = _
      ring
    · push_cast
      rw [hy]
      norm_num [key, quill, Crossed.birch, west, rate, span, tri]
      ring

/-- Allowed changes to a denominator: invisible in the first four digits. -/
structure Tint (h : ℚ) : Prop where
  range : 0 < h ∧ h ≤ 21/20
  digits : ∃ (x : east.ring) (y : west.ring), (x : ℚ) = h ∧ (y : ℚ) = h ∧
    east.key^4 ∣ x-1 ∧ west.key^4 ∣ y-1

theorem Tint.one : Tint 1 := ⟨by norm_num,1,1,rfl,rfl,by simp,by simp⟩

theorem Mark.split_gap {s : ℚ} (a : Painted s) (d : Painted t) (e : Tint h) (b : Bool) :
    Mark b ((ash s-birch t)*h) := by
  obtain ⟨x,f,c,hx,hf,ax,af⟩ := a.digits
  obtain ⟨y,g,l,hy,hg,ay,ag⟩ := d.digits
  obtain ⟨u,v,hu,hv,du,dv⟩ := e.digits
  refine ⟨?_,split east.key (quill east) x y u,split west.key (quill west) g f v,?_,?_,?_⟩
  · have hs := a.range
    have ht := d.range
    have m : 0 < ash s-birch t ∧ ash s-birch t ≤ 1 := by
      norm_num [ash, birch, rate, span, tri]
      constructor <;> linarith
    exact ⟨mul_pos m.1 e.range.1,
      (mul_le_of_le_one_left e.range.1.le m.2).trans e.range.2⟩
  · unfold split
    push_cast
    rw [hx,hy,hu]
    congr 1
    norm_num [ash, birch, key, quill, east, rate, span, tri]
    ring
  · unfold split
    push_cast
    rw [hf,hg,hv]
    congr 1
    norm_num [ash, birch, key, quill, west, rate, span, tri]
    ring
  · cases b
    · exact Trace.ink ax af ay ag (sharpen east) (sharpen west) du dv
    · exact Trace.ink ag (by simpa using ay) af (by simpa using ax)
        (sharpen west) (sharpen east) dv du

theorem Code.minus (a : Code t) : Mark false (1-Crossed.birch t) := by
  simpa [Crossed.ash] using Mark.split_gap Code.zero.painted a.painted Tint.one false

theorem Code.plus (a : Code t) : Mark true (Crossed.ash t) := by
  simpa [Crossed.birch] using Mark.split_gap a.painted Code.one.painted Tint.one true

end MatrixMortality.Crossed
