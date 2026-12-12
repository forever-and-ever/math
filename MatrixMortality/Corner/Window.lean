import MatrixMortality.Echo.Interpreter

/-!
# A return to an incident line

The row is the blank test pulled back through one inverse marked block.
Its extra input digit lies one cell behind the read head. The corresponding
output pair lies one period and one cell behind the write head. At distance
one period the earlier output cancels the input and the later one is the
initial mark.
-/

namespace MatrixMortality.Echo.Beacon
open Scale RationalBlock

variable (p : Beacon)

/-- The observation of the input clock. -/
def sight := p.readout p.scale 1 - p.weight p.scale.r / p.scale.r^p.b

/-- The observation of the output clock, with the sign reversed. -/
def horizon := p.bias p.scale.r + p.b +
  p.weight p.scale.r * (1+p.scale.r^p.b) / p.scale.r^(p.periodSize+p.b)

/-- Number of output ticks, including any final run of waits. -/
def elapsed (ks : List ℕ) (u : ℕ) := ks.sum+u

/-- The phase of the final output clock. -/
def polarity (j : ℕ) (ks : List ℕ) (u : ℕ) :=
  sign (j+ks.length+elapsed ks u)

/-- The scalar equation from any cell boundary. -/
def Return (j : ℕ) (q : List Bool) (ks : List ℕ) (u : ℕ) : Prop :=
  value p.scale.r (ks++[u]) = p.readout p.scale j + p.marks p.scale.r q -
    p.scale.r^ks.length*p.sight +
    p.scale.r^(p.b*q.length)*(p.noise p.scale j ks u +
      (-1:ℚ)^j*gain p.scale.r ks*(-p.scale.r)^u*(p.bias p.scale.r+p.horizon))

theorem return_tick (j : ℕ) (x : Bool) (q : List Bool) (ks : List ℕ) (u : ℕ) :
    p.Return j (x::q) (p.clock j x++ks) u ↔
      p.Return (j+1) (q++p.output j x) ks u := by
  rw [Return,Return,List.append_assoc,value_append,value_clock,clock_length,
    List.length_append,clock_length,List.length_cons,List.length_append,
    show x::q=[x]++q from rfl,marks_append,marks_append,List.length_singleton,
    p.drum_rotate p.scale j,transport,gain_append,clock_gain,pow_succ (-1:ℚ)]
  simp only [Nat.mul_add,Nat.mul_one,pow_add]
  have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
  constructor
  · intro h
    refine mul_left_cancel₀ (pow_pos pos p.b).ne' ?_
    linear_combination h
  · intro h
    linear_combination p.scale.r^p.b*h

theorem polarity_abs (j : ℕ) (ks : List ℕ) (u : ℕ) :
    |polarity j ks u|=1 := abs_sign _

theorem polarity_val (j : ℕ) (ks : List ℕ) (u : ℕ) :
    (polarity j ks u:ℚ)*p.scale.r^(elapsed ks u)=
      (-1:ℚ)^j*gain p.scale.r ks*(-p.scale.r)^u := by
  rw [polarity,cast_sign,gain,neg_pow p.scale.r,neg_pow p.scale.r]
  simp only [elapsed,pow_add]
  ring

private theorem noise_back (j : ℕ) (ks : List ℕ) (u : ℕ) :
    p.scale.Has (p.noise p.scale j ks u +
      (-1:ℚ)^j*gain p.scale.r ks*(-p.scale.r)^u*(2*p.bias p.scale.r+p.b)) (7*p.b) := by
  have last := (((p.bias_small p.scale).mul 2).add (Has.const p.scale p.b)).delay
    (elapsed ks u)
  have small := (p.noise_small p.scale j ks u).add (last.mul (polarity j ks u))
  rw [polarity_abs] at small
  norm_num at small
  convert small using 1
  · rw [← p.polarity_val]
    ring
  · ring

theorem one_mark : p.marks p.scale.r [true]=p.weight p.scale.r := by
  simp [marks,value]

theorem two_marks : p.marks p.scale.r [true,true]=p.weight p.scale.r*(1+p.scale.r^p.b) := by
  simp [marks,value,mul_comm]

variable {p} {j u : ℕ} {q : List Bool} {ks : List ℕ}

/-- Digit equality before the output pulses. Shifting everything by b makes
the two corrections ordinary polynomials, even for the empty word. -/
theorem Return.digits (hit : p.Return j q ks u) (room : p.periodSize ≤ p.b*q.length)
    {i : ℕ} (early : i<p.b+p.b*q.length) :
    (if i<p.b then 0 else ((ks++[u]).getD (i-p.b) 0 : ℤ)) =
      (if i<p.b then 0 else (p.program (j*p.b+(i-p.b)):ℤ) +
        (p.data p.scale q).digit (i-p.b)) -
      (if i<p.b+ks.length then 0 else (p.program (p.b+(i-(p.b+ks.length))) : ℤ)) +
      ((p.data p.scale [true]).delay ks.length).digit i +
      polarity j ks u*((p.data p.scale [true,true]).delay
        (p.b*q.length-p.periodSize+elapsed ks u)).digit i := by
  let a := (p.drum p.scale j).add (p.data p.scale q)
  let b := (p.drum p.scale 1).delay (p.b+ks.length)
  let c := (p.data p.scale [true]).delay ks.length
  let e := (p.data p.scale [true,true]).delay (p.b*q.length-p.periodSize+elapsed ks u)
  obtain ⟨z,zv,zm⟩ := p.noise_back j ks u
  let guide := ((((a.delay p.b).add (b.times (-1))).add c).add
    (e.times (polarity j ks u))).add (z.delay (p.b+p.b*q.length))
  have cap := ((((((p.drum_small p.scale j).add (p.data_small p.scale q)).delay p.b).add
    (((p.drum_small p.scale 1).delay (p.b+ks.length)).times (-1))).add
      ((p.data_small p.scale [true]).delay ks.length)).add
        (((p.data_small p.scale [true,true]).delay
          (p.b*q.length-p.periodSize+elapsed ks u)).times (polarity j ks u))).add
            (zm.delay (p.b+p.b*q.length))
  have wide : 12*(p.b:ℤ)<p.scale.q := by
    have large : 2≤p.stride := le_mul_of_le_of_one_le
      (by have := p.pos; have := p.even; omega) p.period_pos
    have le := mul_le_mul_of_nonneg_left (show (2:ℤ)≤p.stride by exact_mod_cast large)
      (by positivity : 0≤8*(p.b:ℤ)+1)
    change _<(8*(p.b:ℤ)+1)*p.stride
    omega
  have bound : guide.Bound (12*p.b) := by
    convert cap using 1
    rw [polarity_abs]
    norm_num
    ring
  let ds := List.replicate p.b 0 ++ (ks++[u])
  have eq : value p.scale.r ds=guide.val 0 := by
    have zero : value p.scale.r (List.replicate p.b 0)=0 := by
      suffices ∀ n, value p.scale.r (List.replicate n 0)=0 from this _
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,value,ih]; simp
    have pos : 0<p.scale.r := lt_trans zero_lt_one p.scale.big
    have high : p.scale.r^(p.b*q.length-p.periodSize)*p.scale.r^p.periodSize =
        p.scale.r^(p.b*q.length) := by
      rw [← pow_add, Nat.sub_add_cancel room]
    rw [show ds=List.replicate p.b 0 ++ (ks++[u]) from rfl,
      value_append,zero,List.length_replicate,zero_add]
    simp only [guide,a,b,c,e,Stream.add,
      Stream.times,Stream.delay_zero,Int.cast_neg,Int.cast_one,zv,data_value,one_mark,
      two_marks]
    unfold Return at hit
    rw [hit,sight,horizon,← p.polarity_val]
    unfold readout
    simp only [pow_add]
    rw [← high]
    field_simp
    ring
  have matchAt := guide.recover ds bound wide eq i
  have low : (ds.getD i 0 : ℤ)=if i<p.b then 0 else ((ks++[u]).getD (i-p.b) 0 : ℤ) := by
    by_cases h : i<p.b
    · rw [if_pos h,show ds=List.replicate p.b 0 ++ (ks++[u]) from rfl,
        List.getD_append _ _ _ _ (by simpa using h)]
      simp [List.getD,h]
    · rw [if_neg h,show ds=List.replicate p.b 0 ++ (ks++[u]) from rfl,
        List.getD_append_right _ _ _ _ (by simp; omega)]
      simp
  rw [low] at matchAt
  simpa only [guide,Stream.add,Stream.times,if_pos early,add_zero,neg_one_mul,← sub_eq_add_neg,
    a,b,c,e,Stream.delay,drum,periodic,one_mul] using matchAt

end MatrixMortality.Echo.Beacon
