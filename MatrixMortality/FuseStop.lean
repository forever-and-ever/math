import MatrixMortality.FuseMask

/-! # Exact readout of the affine bias at a single live count -/

namespace MatrixMortality.Fuse

theorem pin_armed : Armed pin :=
  ⟨by norm_num [pin],by norm_num [pin],⟨-906848,1081665,by decide,by norm_num [pin]⟩⟩

variable {s t x y : ℚ} {r : Source} {d : ℤ}

theorem Armed.rest_lane {e : ℚ} (he : Armed e) (h : Bias s) : Lane (rest s e) := by
  have z := (he.court h).1
  unfold Lane
  convert z.lane.seal_iff.mp z using 1
  unfold rest
  push_cast
  ring

private theorem terminal_bounds (h : Bias s) : 9/10 < rest s pin ∧ rest s pin < 97/100 := by
  have pos : 0 < 64*court s pin := by linarith only [(pin_armed.court h).2.1]
  unfold rest fee
  rw [lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ pos,
    sub_lt_iff_lt_add, sub_lt_iff_lt_add, div_lt_iff₀ pos]
  unfold court pin
  constructor <;> linarith only [h.lo,h.hi]

/-- The starting point for reading out a given bias. -/
def source (h : Bias s) : Source :=
  ⟨rest s pin,pin_armed.rest_lane h,(terminal_bounds h).1.le,.inr (terminal_bounds h).2.le⟩

private theorem fee_bounds (h : Bias s) : 217 < fee (rest s pin) ∧ fee (rest s pin) < 234 := by
  obtain ⟨lo,hi⟩ := terminal_bounds h
  have pos : 0 < 64*rest s pin := by linarith only [lo]
  rw [fee, lt_sub_iff_add_lt, lt_div_iff₀ pos, sub_lt_iff_lt_add, div_lt_iff₀ pos]
  have court_pos : 0 < 64*court s pin := by linarith only [(pin_armed.court h).2.1]
  have key : (rest s pin + 4 + 41/64)*(64*court s pin) = 13545 := by
    rw [rest,sub_add_cancel,fee,sub_add_cancel,div_mul_cancel₀ _ court_pos.ne']
  constructor
  · refine (mul_lt_mul_iff_left₀ court_pos).mp ?_
    unfold court pin at key ⊢
    linarith only [key,h.hi]
  · refine (mul_lt_mul_iff_left₀ court_pos).mp ?_
    unfold court pin at key ⊢
    linarith only [key,h.lo]

private theorem lower (a : Lane x) (b : Lane y) (m : ℚ) (hm : m ≠ 0)
    (h : Local ((x-y)/(64*m))) : Local ((fee x-fee y)/m) := by
  convert ((((Local.int (-13545)).mul a.inv).mul b.inv).mul h) using 1
  push_cast
  unfold fee
  field_simp [a.ne,b.ne]
  ring

private theorem track {j : ℕ} (a : Bias s) (b : Bias t) (e : Local ((s-t)/262144))
    (h : Seal (fee (rest t pin)-j) d) : Seal (fee (rest s pin)-j) d := by
  have diff : Local ((court s pin-court t pin)/(64*262144)) := by
    convert e.ratio (d := -169) (by decide) using 1
    push_cast
    unfold court
    ring
  have first := lower (pin_armed.court a).1.lane (pin_armed.court b).1.lane 262144
    (by norm_num) diff
  have next : Local ((rest s pin-rest t pin)/(64*4096)) := by
    convert first using 1
    unfold rest
    ring
  have second := lower (pin_armed.rest_lane a) (pin_armed.rest_lane b) 4096 (by norm_num) next
  exact h.adjust (by convert second using 1; ring)

/-- Three possible residues, distinguished by the last two clock blocks. -/
def Trace (s : ℚ) := Local (s/262144) ∨ Local ((s-single 0)/262144) ∨
    Local ((s-single (single 0))/262144)

theorem Trace.zero : Trace 0 := .inl ⟨0,1,odd_one,by norm_num⟩

theorem Trace.pair (h : Bias s) : Trace (Fuse.pair s) := by
  refine .inl ?_
  convert h.low.ratio (d := 11025) (by decide) using 1
  unfold Fuse.pair
  push_cast
  ring

private theorem advance (e : Local ((s-t)/4096)) :
    Local ((single s-single t)/262144) := by
  convert e.ratio (d := -13545) (by decide) using 1
  push_cast
  unfold single
  ring

theorem Trace.single (h : Trace s) : Trace (Fuse.single s) := by
  rcases h with z | o | t
  · refine .inr (.inl (advance ?_))
    convert (Local.num 64).mul z using 1
    ring
  · refine .inr (.inr (advance ?_))
    convert (Local.num 64).mul o using 1
    ring
  · refine .inr (.inr (advance ?_))
    convert ((Local.num 64).mul t).add ((Local.int (-2)).ratio (d := 1747305) (by decide)) using 1
    push_cast
    unfold Fuse.single
    ring

theorem Trace.write (u : List Bool) (a : Bias s) (h : Trace s) :
    Bias (Fuse.write u s) ∧ Trace (Fuse.write u s) := by
  induction u generalizing s with
  | nil => exact ⟨a,h⟩
  | cons t u ih =>
    cases t with
    | false => exact ih a.single h.single
    | true => exact ih a.pair (Trace.pair a)

private theorem signs (a : Bias s) (h : Trace s) :
    Seal (fee (rest s pin)-8) 51 ∨ Seal (fee (rest s pin)-54) 37 ∨
    Seal (fee (rest s pin)-54) 19 := by
  rcases h with z | o | t
  · refine .inl (track (j := 8) a Bias.zero (by simpa using z) ?_)
    exact ⟨58449619,18051511,by decide,by norm_num [rest,court,pin,fee]⟩
  · refine .inr (.inl (track (j := 54) a Bias.zero.single o ?_))
    exact ⟨28402583,18959671,by decide,by norm_num [rest,court,pin,fee,single]⟩
  · refine .inr (.inr (track (j := 54) a Bias.zero.single.single t ?_))
    exact ⟨484976494,398062979,by decide,by norm_num [rest,court,pin,fee,single]⟩

private theorem halt {w : List ℕ} (a : Bias s) (h : Trace s)
    (hv : value r w = rest s pin) : w = [] := by
  by_contra ne
  obtain ⟨lo,hi⟩ := fee_bounds a
  have step (j : ℕ) (d : ℤ) (hd : Seal (fee (rest s pin)-j) d) :
      ∃ i k, Bill (fee (rest s pin)-j) d i k := by
    obtain ⟨l,z,rfl⟩ := List.exists_cons_of_ne_nil ne
    have eq : fee (rest s pin) = j + (fee (rest s pin)-j) := by ring
    obtain ⟨i,k,_,_,b,_⟩ := invoice_cons hv eq hd
    exact ⟨i,k,b⟩
  rcases signs a h with q | q | q
  · obtain ⟨i,k,b⟩ := step 8 51 q
    exact b.stopped (by push_cast; linarith only [lo]) (by push_cast; linarith only [hi])
  · obtain ⟨i,k,b⟩ := step 54 37 q
    exact b.stopped_single (by push_cast; linarith only [lo]) (by push_cast; linarith only [hi])
      (.inl rfl)
  · obtain ⟨i,k,b⟩ := step 54 19 q
    exact b.stopped_single (by push_cast; linarith only [lo]) (by push_cast; linarith only [hi])
      (.inr rfl)

theorem readout {w : List ℕ} (a : Bias s) (b : Bias t) (h : Trace s) :
    value (source b) w = rest s pin ↔ w = [] ∧ s = t := by
  constructor
  · intro e
    obtain rfl := halt a h e
    have eq : 13545/(64*court t pin) = 13545/(64*court s pin) := by
      change rest t pin = rest s pin at e
      unfold rest fee at e
      linarith only [e]
    have pos := (pin_armed.court a).2.1
    have pos' := (pin_armed.court b).2.1
    have mul := (div_eq_div_iff (by linarith only [pos']) (by linarith only [pos])).mp eq
    unfold court at mul
    exact ⟨rfl,by linarith only [mul]⟩
  · rintro ⟨rfl,rfl⟩
    rfl

end MatrixMortality.Fuse
