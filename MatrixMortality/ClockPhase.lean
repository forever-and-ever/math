import MatrixMortality.ClockCut
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# The five phases of a coded clock

At 181 the parameter is a primitive fifth root of unity. The orbit
occupies twelve projective points, while the blocks act on the bias
by opposite rotations of a pentagon. Either gate can accept just two
consecutive vertices of that pentagon.
-/

namespace MatrixMortality.Crossed

open Place Jet

namespace Phase

private abbrev F := ZMod 181

local instance : Fact (Nat.Prime 181) := ⟨by norm_num⟩

/-- A rational with a specified reduction. Only the denominator must be a unit. -/
private def Red (x : ℚ) (u : F) : Prop :=
  ∃ m n : ℤ, (n : F) ≠ 0 ∧ (n : ℚ)*x = m ∧ (n : F)*u = m

variable {x y : ℚ} {u v : F}

private theorem Red.add (h : Red x u) (g : Red y v) : Red (x+y) (u+v) := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  obtain ⟨c,d,hd,hy,hv⟩ := g
  refine ⟨d*a+b*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    linear_combination d*hx + b*hy
  · push_cast
    linear_combination d*hu + b*hv

private theorem Red.mul (h : Red x u) (g : Red y v) : Red (x*y) (u*v) := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  obtain ⟨c,d,hd,hy,hv⟩ := g
  refine ⟨a*c,b*d,by rw [Int.cast_mul]; exact mul_ne_zero hb hd,?_,?_⟩
  · push_cast
    rw [mul_mul_mul_comm,hx,hy]
  · push_cast
    rw [mul_mul_mul_comm,hu,hv]

private theorem Red.neg (h : Red x u) : Red (-x) (-u) := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  exact ⟨-a,b,hb,by rw [mul_neg,hx,Int.cast_neg],by rw [mul_neg,hu,Int.cast_neg]⟩

private theorem Red.zero (h : Red x u) (e : x = 0) : u = 0 := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  have ha : a = 0 := by exact_mod_cast (by simpa [e] using hx.symm : (a : ℚ) = 0)
  exact (mul_eq_zero.mp (by simpa [ha] using hu : (b : F)*u = 0)).resolve_left hb

private theorem nil : Red 0 0 := ⟨0,1,by decide,by simp,by simp⟩

private theorem unit : Red 1 1 := ⟨1,1,by decide,by simp,by simp⟩

private theorem key : Red rate 135 := ⟨31,19,by decide,by norm_num [rate],by decide⟩

private theorem square : Red (rate^2) (135^2) := by
  rw [sq,sq]
  exact key.mul key

private theorem reduce (w : List Bool) :
    Red (scan east.key w).d (scan 135 w).d ∧ Red (scan east.key w).e (scan 135 w).e := by
  induction w with
  | nil => exact ⟨unit,nil⟩
  | cons b w ih =>
    have hd := ih.1
    have he := ih.2
    have hp := (unit.add square).mul (hd.add (key.mul he))
    cases b
    · simp only [scan, fall]
      push_cast
      exact ⟨hd.add ((key.mul (unit.add square)).mul (hd.add (key.mul he))),
        key.neg.mul ((key.mul hd).add ((unit.add square).mul he))⟩
    · simp only [scan, twist]
      push_cast
      rw [sub_eq_add_neg,sub_eq_add_neg]
      exact ⟨hp,hd.add he.neg⟩

private def vertex (i : Fin 12) : Jet F :=
  ⟨if i = 5 then 0 else 1, [0,102,167,1,15,1,20,104,122,136,35,80][i]⟩

private def edge (b : Bool) (i : Fin 12) : Fin 12 :=
  if b then [1,3,4,0,7,9,10,2,5,8,11,6][i]
  else [1,2,0,5,6,8,7,4,3,10,11,9][i]

private def gain (b : Bool) (i : Fin 12) : F :=
  if b then [126,80,1,122,66,177,46,72,60,125,167,168][i]
  else [178,122,136,60,42,3,57,128,1,43,102,56][i]

private def act (b : Bool) (z : Jet F) : Jet F :=
  if b then twist 135 z else fall 135 z

private theorem rotate : ∀ (b : Bool) (i : Fin 12),
    gain b i ≠ 0 ∧
    (act b (vertex i)).d = gain b i*(vertex (edge b i)).d ∧
    (act b (vertex i)).e = gain b i*(vertex (edge b i)).e := by decide

private theorem orbit_vertex (w : List Bool) : ∃ (i : Fin 12) (s : F), s ≠ 0 ∧
    (scan 135 w).d = s*(vertex i).d ∧ (scan 135 w).e = s*(vertex i).e := by
  induction w with
  | nil => exact ⟨0,1,by decide,by decide,by decide⟩
  | cons b w ih =>
    obtain ⟨i,s,hs,hd,he⟩ := ih
    obtain ⟨hg,hk,hl⟩ := rotate b i
    refine ⟨edge b i,s*gain b i,mul_ne_zero hs hg,?_⟩
    rw [mul_assoc,mul_assoc s (gain b i),← hk,← hl]
    cases b <;> simp only [act, scan, fall, twist, hd, he, Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> ring

private def corner (i : ZMod 5) : F := [0,1,43,178,56][i.val]'i.val_lt

private theorem cycle : ∀ i, 1+42*corner i = corner (i+1) ∧
    125*(corner i + -1) = corner (i-1) := by decide

private theorem slide {t : ℚ} {i : ZMod 5} (h : Red t (corner i)) (p : List Bool) :
    Red (write p t) (corner (i+p.count false-p.count true)) := by
  induction p generalizing i t with
  | nil => simpa [write] using h
  | cons b p ih =>
    cases b
    · have a : Red (-(rate^2/span rate)) 42 :=
        ⟨-18259,66100,by decide,by norm_num [span,tri,rate],by decide⟩
      have g := unit.add (a.mul h)
      rw [(cycle i).1] at g
      have h' : Red (ash t) (corner (i+1)) := by
        simpa [ash,sub_eq_add_neg] using g
      simpa [write,List.count_cons,add_assoc,add_comm,add_left_comm] using ih h'
    · have a : Red (-(rate/span rate)) 125 :=
        ⟨-11191,66100,by decide,by norm_num [span,tri,rate],by decide⟩
      have g := a.mul (h.add unit.neg)
      rw [(cycle i).2] at g
      have h' : Red (birch t) (corner (i-1)) := by simpa [birch,sub_eq_add_neg] using g
      simpa [write,List.count_cons,sub_eq_add_neg,add_assoc,add_comm,add_left_comm]
        using ih h'

private def test (z : F) (a : Jet F) : F :=
  (1+135+135^2)*a.d + 135*(z+135^2)*a.e

private theorem occupied {w : List Bool} (h : Reads rate w x) (r : Red x u) :
    ∃ i, test u (vertex i) = 0 := by
  obtain ⟨hd,he⟩ := reduce w
  have h₀ := ((unit.add key).add square).mul hd
  have h₁ := (key.mul (r.add square)).mul he
  have hx := east.lift w
  have e : test u (scan 135 w) = 0 := (h₀.add h₁).zero (by
    unfold Reads at h
    change orbit rate w * (scan east.key w).d =
      ↑(scan east.key w).d + rate*↑(scan east.key w).e at hx
    linear_combination ((scan east.key w).d : ℚ)*h - (x+rate^2)*hx)
  obtain ⟨i,s,hs,ds,es⟩ := orbit_vertex w
  refine ⟨i,(mul_eq_zero.mp (show s*test u (vertex i) = 0 from ?_)).resolve_left hs⟩
  unfold test at e ⊢
  rw [ds,es] at e
  linear_combination e

private theorem accept : ∀ (j : ZMod 5) (i : Fin 12),
    test (corner j+56) (vertex i) = 0 ∨ test (corner j+42) (vertex i) = 0 →
    j = 0 ∨ j = 1 := by decide

private theorem check {c : Bool} {j : ZMod 5} {w : List Bool}
    (r : Red x (corner j)) (h : Gate c x w) : j = 0 ∨ j = 1 := by
  cases c
  · have s : Red (span rate^1/rate^2) 56 :=
      ⟨66100,18259,by decide,by norm_num [rate, span, tri],by decide⟩
    obtain ⟨i,e⟩ := occupied (gate_left.mpr h) (r.add s)
    exact accept j i (.inl e)
  · have s : Red (-(span rate^1/rate^1)) 42 :=
      ⟨-66100,11191,by decide,by norm_num [rate, span, tri],by decide⟩
    obtain ⟨i,e⟩ := occupied (gate_right.mpr h) (r.add s)
    exact accept j i (.inr e)

/-- At either gate an accepted finite code has excess zero or one modulo five. -/
theorem gate {p w : List Bool} {c : Bool} (h : Gate c (write p 0) w) :
    (p.count false : ZMod 5) - p.count true = 0 ∨
    (p.count false : ZMod 5) - p.count true = 1 := by
  have r : Red 0 (corner 0) := nil
  simpa using check (slide r p) h

end Phase

variable {i j : ℤ} {b : Bool} {w s : List Bool}

/-- Excess of first blocks over second blocks, without the two-bit exit. -/
def excess (p : List Bool) : ℤ := (p.count false : ℤ) - p.count true

private theorem concatenate (a p : List Bool) (t : ℚ) :
    write (a ++ p) t = write p (write a t) := by
  induction a generalizing t with
  | nil => rfl
  | cons c a ih =>
    cases c <;> simp only [List.cons_append, write, ih]

/-- A necessary congruence for the two-count test with any written bias. -/
theorem register_phase (n : 0 ≤ i+j)
    (h : Reads rate w (register rate (write s 0) b i j)) :
    (excess s + (i-j) + if b then -1 else 1) % 5 ≤ 1 := by
  obtain ⟨p,z,hi,hj,_,g⟩ := (two_counts (Code.zero.write s).valid n).mp h
  rw [← concatenate] at g
  have c := Phase.gate g
  have d : (excess (s ++ p) : ZMod 5) = (↑(0 : ℤ) : ZMod 5) ∨
      (excess (s ++ p) : ZMod 5) = (↑(1 : ℤ) : ZMod 5) := by
    simpa [excess] using c
  rw [ZMod.intCast_eq_intCast_iff,ZMod.intCast_eq_intCast_iff,Int.ModEq,Int.ModEq] at d
  norm_num [excess,List.count_append] at d
  unfold excess
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi hj ⊢ <;> omega

private theorem lit (n : ℕ) {w : List Bool} (h : Script 0 b i j w) :
    ∃ v, Reads rate v (register rate 0 b (i+n) (j+n)) := by
  induction n generalizing i j w with
  | zero => exact ⟨w,by simpa using h.sound⟩
  | succ n ih =>
    obtain ⟨p,z,hi,hj,rfl,g⟩ := h
    have next : Script 0 b (i+1) (j+1)
        (blocks (false :: true :: p) ++ (!b) :: b :: z) := by
      refine ⟨false :: true :: p,z,?_,?_,rfl,?_⟩
      · simp
        omega
      · simp
        omega
      · simpa [write,ash,birch] using g
    simpa [add_assoc,add_left_comm,add_comm] using ih next

/-- Exact incidence throughout eight consecutive diagonals for each sign. -/
theorem near_diagonal (n : 0 < i+j) (lo : (if b then -2 else -4) ≤ i-j)
    (hi : i-j ≤ if b then 5 else 3) :
    (∃ v, Reads rate v (register rate 0 b i j)) ↔
    if b then i-j = 1 ∨ i-j = 2 else i-j = -1 ∨ i-j = 0 := by
  constructor
  · rintro ⟨v,h⟩
    have e := register_phase (s := []) n.le h
    cases b <;> simp [excess] at lo hi e ⊢ <;> omega
  · cases b
    · rintro (h | h)
      · have a : Script 0 false 0 1 [true,false] :=
          ⟨[],[],by decide,by decide,rfl,
            by norm_num [Gate, write, ash, Lands, orbit, turn, lead, rate, tri]⟩
        convert lit i.toNat a using 5 <;> omega
      · have a : Script 0 false 1 1 [false,false,true,true,false,true] :=
          ⟨[false],[true],by decide,by decide,rfl,
            by norm_num [Gate, write, ash, Lands, orbit, turn, lead, rate, tri]⟩
        convert lit (i-1).toNat a using 5 <;> omega
    · rintro (h | h)
      · have a : Script 0 true 1 0 [false,true,false] :=
          ⟨[],[false],by decide,by decide,rfl,
            by norm_num [Gate, write, ash, Lands, orbit, turn, lead, rate, tri]⟩
        convert lit j.toNat a using 5 <;> omega
      · have a : Script 0 true 2 0 [false,false,true,false,true] :=
          ⟨[false],[],by decide,by decide,rfl,
            by norm_num [Gate, write, ash, Lands, orbit, turn, lead, rate, tri]⟩
        convert lit j.toNat a using 5 <;> omega

end MatrixMortality.Crossed
