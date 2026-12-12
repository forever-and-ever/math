import Planar.Settlement

/-! Encode an enabled edge as row motion, a three-lane crossing,
more row motion and one arithmetic command. -/

namespace Planar.Street
open Mortality OneCounter Sieve

variable {x i l c j d : Nat} {e : Edge Nat}

theorem high (x : Nat) (slot : l ≤ 3200) (row : l%4=0) (col : High c) : Site x l c := by
  have bound : 0 < c ∧ c ≤ 370008 := by
    rcases col with ⟨s, hs, rfl⟩ | ⟨o, t, ht, rfl⟩
    · have := input_bound hs
      omega
    · have := key_bound o ht
      omega
  exact ⟨slot, bound.1, bound.2, by omega, fun _ => col,
    fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩

private theorem along (hx : 4 ≤ x) (op : Edit) (p : Site x l c) (q : Site x j d)
    (eq : match op with
      | .row => j=l+4 ∧ d=c
      | .lane => j=l+1 ∧ d=c
      | .column => j=l ∧ d=c+1) :
    program.Step (pack x l c) (pack x j d) :=
  slide_encode op (encode p hx) (encode q hx) q eq

private theorem rows (hx : 4 ≤ x) (col : High c)
    (start : l%4=0) (last : j%4=0) (le : l≤j) (stop : j≤3200) :
    Reaches program.Step (pack x l c) (pack x j c) := by
  have walk (k : Nat) (endAt : l+4*k≤3200) :
      Reaches program.Step (pack x l c) (pack x (l+4*k) c) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      exact .tail (ih (by omega)) (along hx .row (high x (by omega) (by omega) col)
        (high x endAt (by omega) col) ⟨by omega, rfl⟩)
  obtain ⟨k, eq⟩ : ∃ k, j=l+4*k := ⟨(j-l)/4, by omega⟩
  subst j
  exact walk k stop

private theorem editSite (x i : Nat) (hi : i < 378) (lo : 0 < c) (upper : c ≤ 370008) :
    Site x (8*i+2) c :=
  ⟨by omega, lo, upper, by omega, fun _ => False.elim (by omega),
    fun _ _ => False.elim (by omega), fun _ _ => False.elim (by omega)⟩

private theorem writeKey (hx : 4 ≤ x) (hi : i < 378) (lo : 0 < c) (le : c ≤ d) (upper : d ≤ 370008) :
    Reaches program.Step (pack x (8*i+2) c) (pack x (8*i+2) d) := by
  induction d, le using Nat.le_induction with
  | base => exact .refl _
  | succ d h ih =>
    exact .tail (ih (by omega)) (along hx .column
      (editSite x i hi (by omega) (by omega)) (editSite x i hi (by omega) upper) ⟨rfl, rfl⟩)

private theorem enterSite (gate : Open x i e) (hi : i < 378) :
    Site x (8*i+1) (input e.source) := by
  have b := input_bound (Network.program_bounds gate.mem).1
  refine ⟨by omega, b.1, by omega, by omega, fun _ => False.elim (by omega), ?_,
    fun _ _ => False.elim (by omega)⟩
  intro j eq
  obtain rfl : j=i := by omega
  exact ⟨e, gate, rfl⟩

private theorem leaveSite (gate : Open x i e) (hi : i < 378) :
    Site x (8*i+3) ((job e.instruction).key e.target) := by
  have b := key_bound (job e.instruction) (Network.program_bounds gate.mem).2.1
  refine ⟨by omega, by omega, b.2.1, by omega, fun _ => False.elim (by omega),
    fun _ _ => False.elim (by omega), ?_⟩
  intro j eq
  obtain rfl : j=i := by omega
  exact ⟨e, gate, rfl⟩

theorem route (hx : 4 ≤ x) (gate : Open x i e) :
    Reaches program.Step (pack x 0 (input e.source))
      (pack x 3200 ((job e.instruction).key e.target)) := by
  have hi : i < 378 := by
    have bound := (List.getElem?_eq_some_iff.mp gate.atRow).choose
    exact fixedProgram_edge_count ▸ bound
  have bounds := Network.program_bounds gate.mem
  have src : High (input e.source) := .inl ⟨_, bounds.1, rfl⟩
  have dst : High ((job e.instruction).key e.target) := .inr ⟨_, _, bounds.2.1, rfl⟩
  have left := input_bound bounds.1
  have right := key_bound (job e.instruction) bounds.2.1
  have arrival := rows (l := 0) (j := 8*i) hx src rfl (by omega) (by omega) (by omega)
  have first := along hx .lane (high x (by omega : 8*i≤3200) (by omega) src)
    (enterSite gate hi) ⟨rfl, rfl⟩
  have second := along hx .lane (enterSite gate hi) (editSite x i hi left.1 (by omega)) ⟨rfl, rfl⟩
  have write := writeKey hx hi left.1 (by omega) right.2.1
  have third := along hx .lane (editSite x i hi (by omega) right.2.1) (leaveSite gate hi) ⟨rfl, rfl⟩
  have fourth := along hx .lane (leaveSite gate hi) (high x (by omega : 8*i+4≤3200) (by omega) dst)
    ⟨rfl, rfl⟩
  have exit := rows (l := 8*i+4) (j := 3200) hx dst (by omega) rfl (by omega) le_rfl
  exact (((((arrival.tail first).tail second).trans write).tail third).tail fourth).trans exit

/-- The exponent at a machine boundary. -/
def address (s : Configuration Nat) := pack s.counter 0 (input s.state)

theorem compile_step {s t : Configuration Nat} (step : Guarded s t) :
    Reaches program.Step (address s) (address t) := by
  obtain ⟨⟨e, mem, src, dst, run⟩, hx, hy⟩ := step
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
  have gate : Open s.counter i e := ⟨hi, _, run⟩
  have hb := (Network.program_bounds mem).2.1
  have key := high s.counter (l := 3200) le_rfl rfl
    (c := (job e.instruction).key e.target) (.inr ⟨_, _, hb, rfl⟩)
  have dest := high t.counter (l := 0) (by decide) rfl (c := input e.target) (.inl ⟨_, hb, rfl⟩)
  unfold address
  rw [← src, ← dst]
  exact (route hx gate).tail (settle (encode key hx) (encode dest hy) dest (effect mem run))

theorem compile_run {s t : Configuration Nat} (path : Reaches Guarded s t) :
    Reaches program.Step (address s) (address t) := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih => exact ih.trans (compile_step step)

end Planar.Street
