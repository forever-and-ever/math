import Planar.Net

/-! # Accuracy of a prefix image -/

namespace Planar.Sieve.Cell
open Mortality Tape Spell
noncomputable section

theorem next (w : List Bool) (b : Bool) : trace (w++[b])=(trace w).child b := by
  simp [trace,List.foldl_append]

theorem pitch_size : 1800000000000≤pitch.r ∧ pitch.r≤2000000000000 := by decide +kernel

theorem center_size : 450000000000000000≤center.r ∧ center.r≤470000000000000000 :=
  by decide +kernel

theorem pitch_pos : 0<pitch.r := lt_of_lt_of_le (by decide) pitch_size.1

theorem center_ok : 0≤center.r ∧ center.r≤grid :=
  ⟨(by decide : (0:Int)≤450000000000000000).trans center_size.1,
    center_size.2.trans (by decide)⟩

theorem image (l : Lens) (w : List Bool) :
    (trace w).a.Fits (l.read w 0) (5*w.length) ∧
    (trace w).b.Fits (l.read w 1) (5*w.length) := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨⟨by simp [trace,start,Lens.read],by simp [trace,start,Lens.read]⟩,
      ⟨by simp [trace,start,Lens.read],by simp [trace,start,Lens.read]⟩⟩
  | append_singleton w b ih =>
    have lo := l.in_read w (x := 0) ⟨le_rfl,zero_le_one⟩
    have hi := l.in_read w (x := 1) ⟨zero_le_one,le_rfl⟩
    have len : (5*((w++[b]).length:R))=5*w.length+4+1 := by
      simp
      ring
    have lift {x : R} {s : Shadow} (f : s.Fits x (5*w.length)) : s.Fits x (5*w.length+4+1) :=
      ⟨f.real.trans (by linarith),f.residue⟩
    rw [len,next,l.read_append,l.read_append]
    cases b
    · have val := ih.1.blend ih.2 l.left_fits lo hi (by decide)
      rw [← l.endpoints] at val
      simpa [child,Lens.read,Lens.letter] using And.intro val (lift ih.1)
    · have val := ih.2.blend ih.1 l.right_fits hi lo (by decide)
      rw [← l.affine] at val
      simpa [child,Lens.read,Lens.letter,mix,sub_eq_add_neg] using And.intro (lift ih.2) val

theorem center_fits (l : Lens) : center.Fits l.origin 421 := by
  have est : center.Fits (l.read (zero++zero) 0) 420 := by
    have e := (image l (zero++zero)).1
    rw [show (zero++zero).length=84 by decide] at e
    norm_num at e
    exact e
  have val : l.read (zero++zero) 0=l.origin-grain^2*l.origin := by
    rw [l.read_append,l.zero_shift,l.zero_shift]; ring
  rw [val] at est
  refine ⟨?_,?_⟩
  · have tiny : grid*grain^2*l.origin ≤ 1 := by
      have r := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:R)≤5000000000) grain_pos.le)
        grain_tiny.le 2
      have h := mul_le_mul_of_nonneg_left l.origin_in.2
        (mul_nonneg (by norm_num [grid] : (0:R)≤grid) (sq_nonneg grain))
      norm_num [grid] at h ⊢
      linarith only [h,r]
    have nonneg : 0 ≤ grid*grain^2*l.origin :=
      mul_nonneg (mul_nonneg (by norm_num [grid]) (sq_nonneg _)) l.origin_in.1
    have bound := abs_le.mp est.real
    rw [abs_le]
    constructor <;> linarith only [bound.1,bound.2,tiny,nonneg]
  · have h : pole^22 ∣ grain^2 := by
      rw [grain,← pow_mul]
      exact (pow_dvd_pow _ (show 22≤14*2 by decide)).trans (pow_dvd_pow_of_dvd q_pole _)
    rw [← sub_add_cancel l.origin (grain^2*l.origin),add_sub_right_comm]
    exact dvd_add est.residue (dvd_mul_of_dvd_left h _)

theorem pitch_fits (l : Lens) : pitch.Fits l.scale 420 := by
  have shifted := (image l one).1
  have plain := (image l zero).1
  rw [l.one_shift,show one.length=42 by decide] at shifted
  rw [show zero.length=42 by decide] at plain
  refine ⟨?_,?_⟩
  · have h := abs_le.mp shifted.real
    have k := abs_le.mp plain.real
    simp only [pitch,Int.cast_sub,abs_le]
    norm_num [grid] at h k ⊢
    constructor <;> linarith only [h.1,h.2,k.1,k.2]
  · simp only [pitch,Int.cast_sub]
    rw [show l.scale-((trace one).a.m-(trace zero).a.m) =
        l.read zero 0+l.scale-(trace one).a.m-(l.read zero 0-(trace zero).a.m) by ring]
    exact dvd_sub shifted.residue plain.residue

end
end Planar.Sieve.Cell
