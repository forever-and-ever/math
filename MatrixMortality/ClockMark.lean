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
  range : 0 < h ∧ h ≤ 1
  ink : ∃ (x : east.ring) (y : west.ring) (c : Bool), (x : ℚ) = h ∧ (y : ℚ) = h ∧
    if b then Flank west.key y c ∧ Rim east.key x c
    else Flank east.key x c ∧ Rim west.key y c

section Digits

variable {R : Type} [CommRing R] {r x z : R}

/-- Possible low digits; the true tag means residue zero. -/
private def Trace (r x : R) (c : Bool) : Prop :=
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

private theorem Trace.flank (a : Trace r x b) (hz : z = 1-r+r^4*z) :
    Flank r (1-r*z*(1-x)) b := by
  cases b
  · obtain ⟨v,hv⟩ := a
    exact ⟨z*v, by linear_combination r*z*hv⟩
  · change r^3 ∣ _ ∨ _
    change r^2 ∣ x ∨ _ at a
    rcases a with ⟨v,hv⟩ | ⟨m,hm,v,hv⟩
    · left
      rw [hz,hv]
      stripTerms
    · refine .inr ⟨m+1,?_,?_⟩
      · rcases hm with rfl | rfl
        · exact .inl (by ring)
        · exact .inr (by ring)
      · rw [hz,eq_add_of_sub_eq hv]
        stripTerms

private theorem Trace.rim (a : Trace r x (!b)) (hz : z = 1-r+r^4*z) :
    Rim r (1-r^2*z*x) b := by
  cases b
  · change r^2 ∣ x ∨ _ at a
    simp only [Rim, Bool.false_eq_true, ↓reduceIte]
    rcases a with ⟨v,hv⟩ | ⟨m,_,v,hv⟩
    · rw [hv]
      stripTerms
    · rw [eq_add_of_sub_eq hv]
      stripTerms
  · obtain ⟨v,hv⟩ := a
    simp only [Rim, ↓reduceIte]
    rw [eq_add_of_sub_eq hv,hz]
    stripTerms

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

private theorem Code.digits (a : Code t) :
    ∃ (x : east.ring) (y : west.ring) (c : Bool), (x : ℚ) = t ∧ (y : ℚ) = 1-t ∧
      Trace east.key x c ∧ Trace west.key y (!c) := by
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

theorem Code.minus (a : Code t) : Mark false (1-Crossed.birch t) := by
  obtain ⟨x,y,c,hx,hy,e,d⟩ := a.digits
  refine ⟨?_,_,_,c,?_,?_,e.flank (sharpen east),d.rim (sharpen west)⟩
  · have ht := a.valid.range
    norm_num [Crossed.birch, rate, span, tri]
    constructor <;> linarith
  · push_cast
    rw [hx]
    norm_num [key, quill, Crossed.birch, east, rate, span, tri]
    ring
  · push_cast
    rw [hy]
    norm_num [key, quill, Crossed.birch, west, rate, span, tri]
    ring

theorem Code.plus (a : Code t) : Mark true (Crossed.ash t) := by
  obtain ⟨x,y,c,hx,hy,e,d⟩ := a.digits
  have e' : Trace east.key x (!(!c)) := by simpa using e
  refine ⟨?_,_,_,!c,?_,?_,d.flank (sharpen west),e'.rim (sharpen east)⟩
  · have ht := a.valid.range
    norm_num [Crossed.ash, rate, span, tri]
    constructor <;> linarith
  · push_cast
    rw [hx]
    norm_num [key, quill, Crossed.ash, east, rate, span, tri]
  · push_cast
    rw [hy]
    norm_num [key, quill, Crossed.ash, west, rate, span, tri]

end MatrixMortality.Crossed
