import MatrixMortality.RelayKernel

/-!
# Mounting the program on the seven-phase kernel

The plate records exact rational values, not truncated expansions.
The only size inputs are on the fast taps and the background. The
lengths of the pulse plans and of the physical witness play no role.
-/

namespace MatrixMortality.HeptagonalRelay
open ReturnHinge

/-- Circuit data in digit coordinates. -/
structure Plate (q : ℚ) where
  /-- Digits per frame. -/
  frame : ℕ
  /-- Separation between consecutive members of a train. -/
  pitch : ℕ
  /-- Second signal track. -/
  echo : ℕ
  /-- First challenge. -/
  left : ℕ
  /-- Second challenge. -/
  right : ℕ
  /-- Origin of the high response. -/
  lag : ℕ
  /-- Fast part of a write. -/
  taps : ℚ
  /-- One full frame of background. -/
  bed : ℚ

namespace Plate

variable {q : ℚ} (p : Plate q)

/-- One train shift. -/
def x := (q^7)^p.pitch

/-- Simultaneous challenge subtraction. -/
def challenge := -((q^7)^p.left)-(q^7)^p.right

/-- Two copies of the signal. -/
def twin := 1+(q^7)^p.echo

/-- Combined fast, marker, challenge and signal terms. -/
def mask := p.taps+(q^7)^(p.lag-1)+(q^7)^p.lag*p.challenge+
  (q^7)^(p.lag-p.pitch)*(p.twin*blade p.x/wheel p.x)

/-- Periodic origin with all positive frame writes still pending. -/
def base := (p.bed-p.mask*(q^7)^p.frame)/(1-(q^7)^p.frame)+p.challenge

/-- The four parameters of the physical reader. -/
def dial : Dial q := ⟨p.mask,p.base,p.twin*gear p.x,rim p.x⟩

/-- Numerical hypotheses at a fixed fast-tap bound B. -/
structure Ready (s : Place q) (B : ℕ) : Prop where
  /-- First background places occur within one frame. -/
  frame : 2 ≤ p.frame
  /-- The train denominator does not alter the first two digits. -/
  pitch : 2 ≤ p.pitch
  /-- Signal tracks are apart. -/
  echo : 2 ≤ p.echo
  /-- Initial challenge positions are clear. -/
  left : 2 ≤ p.left
  /-- Both challenges avoid the first two places. -/
  right : 2 ≤ p.right
  /-- The first high term is later than the entire guard. -/
  lag : p.pitch+25 ≤ p.lag
  /-- Fixed leading part of the fast taps. -/
  taps : ∃ y, Meter s B y ∧ p.taps = pack q apron y
  /-- Leading bits of the background. -/
  bed : Deferred s B 2 (p.bed-q^7)

/-- A common budget for the four remainders. -/
def fee (B : ℕ) := 4*B+100

variable {p} {s : Place q} {B : ℕ}

namespace Ready

theorem shifted (a : p.Ready s B) (h : Quiet q (fee B)) : Deferred s 1 2 p.x :=
  Deferred.power s h.small a.pitch

theorem mesh (a : p.Ready s B) (h : Quiet q (fee B)) : Mesh s p.x :=
  Mesh.build (a.shifted h) (by decide) h

theorem challenges (a : p.Ready s B) (h : Quiet q (fee B)) :
    Deferred s 2 2 p.challenge :=
  ((Deferred.power s h.small a.left).neg.sub (Deferred.power s h.small a.right)).relax
    (by norm_num)

theorem gain (a : p.Ready s B) (h : Quiet q (fee B)) :
    Deferred s 18 2 (p.dial.gain-1) := by
  have m := a.mesh h
  have line : p.dial.gain-1 = gear p.x-1+(q^7)^p.echo*gear p.x := by
    change p.twin*gear p.x-1 = _
    rw [twin]
    ring
  rw [line]
  exact ((m.gain (a.shifted h)).add
    ((Deferred.power s h.small a.echo).mul m.gear_bound)).relax (by norm_num)

theorem high (a : p.Ready s B) (h : Quiet q (fee B)) :
    Deferred s 27 25 (p.mask-p.taps) := by
  have m := a.mesh h
  have tracks : Meter s 2 p.twin := (Meter.one.add
    ((Meter.scale h.small 7).power p.echo)).relax (by norm_num)
  have coeff : Meter s 24 (p.twin*blade p.x/wheel p.x) := by
    rw [div_eq_mul_inv]
    exact ((tracks.mul m.blade_bound).mul m.outer).relax (by norm_num)
  have lag := a.lag
  have pitch := a.pitch
  have marker := Deferred.power s h.small (show 25 ≤ p.lag-1 by omega)
  have test := ((a.challenges h).total h.small).later p.lag
  have pulse := coeff.later (p.lag-p.pitch)
  rw [mask,show ∀ b c d : ℚ, p.taps+b+c+d-p.taps = b+c+d by intros; ring]
  exact ((marker.add (test.lower h.small (by omega))).add (pulse.lower h.small
    (by omega))).relax (by norm_num)

theorem pack_shift (q x y : ℚ) (ds : List ℤ) :
    pack q ds (x+y) = pack q ds x+(q^7)^ds.length*y := by
  induction ds with
  | nil => simp [pack]
  | cons d ds ih =>
    rw [pack,pack,ih,List.length_cons,pow_succ' (q^7)]
    ring

theorem mask (a : p.Ready s B) (h : Quiet q (fee B)) :
    ∃ y, Meter s (B+27) y ∧ p.mask = pack q apron y := by
  obtain ⟨x,v,eq⟩ := a.taps
  obtain ⟨y,t,line⟩ := a.high h
  exact ⟨_,v.add t,by rw [pack_shift,← eq,show apron.length=25 from rfl,← line]; ring⟩

private theorem priced (a : p.Ready s B) (h : Quiet q (fee B)) :
    Meter s (B+47) p.mask := by
  obtain ⟨y,v,line⟩ := a.mask h
  have rest := v.damp ((Meter.scale h.small 7).power 5)
  have cost (k : ℕ) : Meter s (B+27+k) (pack q (List.replicate k 1) ((q^7)^5*y)) := by
    induction k with
    | zero => simpa [pack] using rest
    | succ k ih =>
      rw [List.replicate_succ,pack,Int.cast_one]
      exact (Meter.one.add (ih.damp (Meter.scale h.small 7))).relax (by push_cast; linarith)
  rw [line,apron,pack_append,pack_zero]
  exact (cost 20).relax (by norm_num; linarith)

theorem periodic (a : p.Ready s B) (h : Quiet q (fee B)) :
    1-(q^7)^p.frame ≠ 0 ∧ Meter s 2 (1-(q^7)^p.frame)⁻¹ := by
  have tail := (Deferred.power s h.small (show 1 ≤ p.frame from (by decide : 1 ≤ 2).trans
    a.frame)).neg
  have low : Deferred s 1 1 (1-(q^7)^p.frame-1) := by simpa using tail
  exact low.inverse h.small (by linarith [h.size])

theorem base (a : p.Ready s B) (h : Quiet q (fee B)) :
    Deferred s (fee B) 2 (p.dial.base-q^7) := by
  have den := a.periodic h
  have front := (Meter.scale h.small 7).sub (a.priced h)
  have high := (Deferred.power s h.small a.frame).mul front
  have diff := ((a.bed.add high).mul den.2).add (a.challenges h)
  have line : p.dial.base-q^7 = (p.bed-q^7+(q^7)^p.frame*(q^7-p.mask))*
      (1-(q^7)^p.frame)⁻¹+p.challenge := by
    change p.base-q^7 = _
    have nz := den.1
    rw [Plate.base]
    field_simp
    ring
  rw [line]
  exact diff.relax (by rw [fee]; push_cast; linarith)

theorem program (a : p.Ready s B) (h : Quiet q (fee B)) : Program p.dial s (fee B) := by
  obtain ⟨_,m,line⟩ := a.mask h
  have pos : (0:ℚ) ≤ B := by positivity
  refine ⟨⟨_,m.relax ?_,line⟩,a.base h,(a.gain h).relax ?_,
    ((a.mesh h).offset (a.shifted h)).relax ?_⟩
  · rw [fee]; push_cast; linarith
  · rw [fee]; push_cast; linarith
  · rw [fee]; push_cast; linarith

end Ready
end Plate
end MatrixMortality.HeptagonalRelay
