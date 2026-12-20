import MatrixMortality.ClockEcho

/-!
# Biases of a second pass

The initial bias can have a simple pole at one observer. One block
restores integrality and a second makes the two residues complementary.
Only the last step requires that linkage.
-/

namespace MatrixMortality.Crossed

open Place

variable {t : ℚ} {n i j : ℕ} {f : Place}

/-- Integral representatives of the two readings, linked in the final column. -/
def Dry (n : ℕ) (t : ℚ) : Prop :=
  ∃ (x : east.ring) (y : west.ring), (x : ℚ) = t ∧ (y : ℚ) = 1-t ∧
    (east.key ∣ x ∨ east.key ∣ x-1) ∧ (west.key ∣ y ∨ west.key ∣ y-1) ∧
    (n = 0 → (east.key ∣ x ∧ west.key^2 ∣ y-1) ∨ (west.key ∣ y ∧ east.key^2 ∣ x-1))

/-- An integral bias or a simple pole with leading coefficient −1. -/
def Place.Wet (f : Place) (t : ℚ) : Prop :=
  ∃ x : f.ring, (x : ℚ) = f.r*t ∧ (f.key ∣ x ∨ f.key ∣ x+1)

/-- Initial poles require spare depth at both observers. -/
def Dye (n i j : ℕ) (t : ℚ) : Prop :=
  Dry n t ∨ 2 ≤ n ∧ 0 < i ∧ 0 < j ∧ east.Wet t ∧ west.Wet (1-t)

theorem Place.clear_whole {x : f.ring} (hx : (x : ℚ) = t) (i : ℕ) : f.Clear i t :=
  ⟨f.key^i*x, by push_cast; rw [hx]; rfl⟩

theorem Place.Wet.clear (a : f.Wet t) (hi : 0 < i) : f.Clear i t := by
  obtain ⟨x,hx,_⟩ := a
  obtain _ | i := i
  · contradiction
  exact ⟨f.key^i*x,by
    push_cast
    rw [hx,pow_succ,mul_assoc]
    rfl⟩

theorem Dye.clear (a : Dye n i j t) : east.Clear i t ∧ west.Clear j (1-t) := by
  rcases a with ⟨x,y,hx,hy,_⟩ | ⟨_,hi,hj,e,d⟩
  · exact ⟨clear_whole hx _,clear_whole hy _⟩
  · exact ⟨e.clear hi,d.clear hj⟩

theorem Place.wet_left (f : Place) : f.Wet (-1/f.r) :=
  ⟨-1,by have hr := f.pos; push_cast; field_simp,.inr (by simp)⟩

theorem Place.wet_right (f : Place) : f.Wet (1+f.r) :=
  ⟨f.key*(1+f.key),by push_cast; rfl,.inl (dvd_mul_right _ _)⟩

private theorem Place.Wet.left (a : f.Wet t) :
    ∃ x : f.ring, (x : ℚ) = 1-f.r^2/span f.r*t ∧ f.key ∣ x-1 := by
  obtain ⟨x,hx,_⟩ := a
  let z : f.ring := ⟨1/span f.r,f.unit⟩
  refine ⟨1-f.key*z*x,?_,⟨-z*x,by ring⟩⟩
  push_cast
  rw [hx]
  unfold z key
  simp only
  ring

private theorem Place.Wet.right (a : f.Wet t) :
    ∃ x : f.ring, (x : ℚ) = -(f.r/span f.r)*(t-1) ∧ (f.key ∣ x ∨ f.key ∣ x-1) := by
  obtain ⟨x,hx,h⟩ := a
  let z : f.ring := ⟨1/span f.r,f.unit⟩
  refine ⟨z*(f.key-x),?_,?_⟩
  · push_cast
    rw [hx]
    unfold z key
    simp only
    ring
  · rcases h with ⟨v,hv⟩ | ⟨v,hv⟩
    · exact .inl ⟨z*(1-v),by linear_combination -z*hv⟩
    · have hz : z*summit f.key = 1 := by
        refine Subtype.ext ?_
        unfold summit
        push_cast
        unfold z key span tri
        simp only
        have hr := f.pos
        field_simp
      exact .inr ⟨-z*(v+f.key+f.key^2),by
        unfold summit at hz
        linear_combination hz - z*hv⟩

private theorem ash_view (t : ℚ) :
    -(west.r/span west.r)*(1-t-1) = 1-ash t := by
  norm_num [ash, west, rate, span, tri]

private theorem birch_view (t : ℚ) :
    1-west.r^2/span west.r*(1-t) = 1-birch t := by
  norm_num [birch, west, rate, span, tri]
  ring

theorem Dye.ash (a : Dye (n+1) i j t) : Dry n (Crossed.ash t) := by
  rcases a with ⟨x,y,hx,hy,_⟩ | ⟨hn,_,_,e,d⟩
  · obtain ⟨u,hu,eu⟩ := whole_left x
    obtain ⟨v,hv,dv⟩ := whole_right y
    exact ⟨u,v,by rw [hu,hx]; rfl,by rw [hv,hy,ash_view],
      .inr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans eu),.inl dv,fun _ => .inr ⟨dv,eu⟩⟩
  · obtain ⟨u,hu,eu⟩ := e.left
    obtain ⟨v,hv,dv⟩ := d.right
    exact ⟨u,v,hu,hv.trans (ash_view _),.inr eu,dv,by omega⟩

theorem Dye.birch (a : Dye (n+1) i j t) : Dry n (Crossed.birch t) := by
  rcases a with ⟨x,y,hx,hy,_⟩ | ⟨hn,_,_,e,d⟩
  · obtain ⟨u,hu,eu⟩ := whole_right x
    obtain ⟨v,hv,dv⟩ := whole_left y
    exact ⟨u,v,by rw [hu,hx]; rfl,by rw [hv,hy,birch_view],.inl eu,
      .inr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans dv),fun _ => .inl ⟨eu,dv⟩⟩
  · obtain ⟨u,hu,eu⟩ := e.right
    obtain ⟨v,hv,dv⟩ := d.left
    exact ⟨u,v,hu,hv.trans (birch_view _),eu,.inr dv,by omega⟩

end MatrixMortality.Crossed
