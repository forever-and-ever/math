import MatrixMortality.Echo.Beacon

/-!
# A growing queue of bits

Every bit produces two blank periods. A marked bit inserts two extra
positions, marked only if its table entry fires. Hence the end of the
queue, modulo the period, knows twice the number of marks already read.
Termination means a blank queue, not a short one.
-/

namespace MatrixMortality.Echo.Beacon

variable (b : Beacon)

/-- One mark at position i, with z blank cells following it. -/
def dot (i z : ℕ) : List Bool :=
  List.replicate i false ++ true :: List.replicate z false

/-- Encode a residue by a single mark. -/
def write (i : ℕ) := dot i (b.period-(i+1))

/-- Long initial blank padding makes the first period observable at any later time. -/
def initial (q : List ℕ) := q.flatMap b.write ++ List.replicate (3*b.period) false

/-- The word emitted by one cell. -/
def output (j : ℕ) (x : Bool) : List Bool :=
  List.replicate b.period false ++ if x then
    match b.fire (j%b.period) with
    | none => List.replicate (b.period+2) false
    | some i => List.replicate i false ++ true :: true :: List.replicate (b.period-i) false
  else List.replicate b.period false

theorem output_size (j : ℕ) (x : Bool) :
    (b.output j x).length = 2*b.period+2*x.toNat := by
  cases x with
  | false => simp [output,two_mul]
  | true =>
    cases act : b.fire (j%b.period) with
    | none => simp [output,act,two_mul,add_assoc]
    | some i =>
      have := (b.safe _ _ act).1
      simp [output,act]
      omega

/-- Project to the residues of the remaining marked cells. -/
def nodes : ℕ → List Bool → List ℕ
  | _, [] => []
  | i, false :: q => nodes (i+1) q
  | i, true :: q => i%b.period :: nodes (i+1) q

theorem nodes_append (i : ℕ) (w v : List Bool) :
    b.nodes i (w++v) = b.nodes i w ++ b.nodes (i+w.length) v := by
  induction w generalizing i with
  | nil => simp [nodes]
  | cons a w ih =>
    cases a <;> simp [nodes,ih,Nat.add_assoc,Nat.add_comm 1]

@[simp] theorem nodes_blank (i z : ℕ) : b.nodes i (List.replicate z false)=[] := by
  induction z generalizing i with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,nodes,ih]

theorem blank_iff (i : ℕ) (w : List Bool) :
    b.nodes i w=[] ↔ w=List.replicate w.length false := by
  induction w generalizing i with
  | nil => simp [nodes]
  | cons a w ih =>
    cases a <;> simp [nodes,ih,List.replicate_succ]

private theorem produce (d j k u : ℕ) (phase : u%b.period=(2*k+d)%b.period) :
    b.nodes u (b.output j true) = b.fromPhase d k (j%b.period) := by
  cases act : b.fire (j%b.period) with
  | none => simp [output,fromPhase,burst,act]
  | some i =>
    have shift (n : ℕ) : (u+n)%b.period=(2*k+d+n)%b.period := by
      rw [Nat.add_mod u,phase,← Nat.add_mod]
    simp [output,fromPhase,burst,act,nodes_append,nodes,Nat.add_assoc,shift,
      add_left_comm (2*k+d) b.period]

/-- Eventually only blank cells remain. -/
inductive Extinct : ℕ → List Bool → Prop
  | blank {j : ℕ} {w : List Bool} : b.nodes j w=[] → Extinct j w
  | tick {j : ℕ} {x : Bool} {w : List Bool} :
      Extinct (j+1) (w++b.output j x) → Extinct j (x::w)

variable {b} {w : List Bool} {d k j n : ℕ}

private theorem shift (x : Bool) (j k : ℕ)
    (phase : (j+(x::w).length)%b.period=(2*k+d)%b.period) :
    (j+1+(w++b.output j x).length)%b.period=(2*(k+x.toNat)+d)%b.period := by
  have pass := congrArg (fun a => (a+2*x.toNat)%b.period) phase
  rw [List.length_append,b.output_size]
  rw [show j+1+(w.length+(2*b.period+2*x.toNat))=
    j+(x::w).length+2*x.toNat+b.period+b.period by simp; omega,Nat.add_mod_right,
    Nat.add_mod_right,mul_add,add_right_comm (2*k) (2*x.toNat)]
  simpa only [Nat.mod_add_mod] using pass

private theorem active (j k : ℕ)
    (phase : (j+(true::w).length)%b.period=(2*k+d)%b.period) :
    b.nodes (j+1) (w++b.output j true) =
      b.nodes (j+1) w ++ b.fromPhase d k (j%b.period) := by
  rw [nodes_append,produce b d j k]
  rwa [show j+1+w.length=j+(true::w).length by simp; omega]

private theorem reflect (run : b.Extinct j w)
    (phase : (j+w.length)%b.period=(2*k+d)%b.period) :
    Ends (b.fromPhase d) k (b.nodes j w) := by
  induction run generalizing k with
  | blank empty => rw [empty]; exact ⟨0,.nil _⟩
  | @tick j x w _ ih =>
    have next := ih (shift x j k phase)
    cases x with
    | false => simpa [nodes_append,output,nodes] using next
    | true =>
      rw [active j k phase] at next
      obtain ⟨m,hit⟩ := next
      exact ⟨m+1,.cons hit⟩

private theorem realize (run : Drains (b.fromPhase d) k (b.nodes j w) n)
    (phase : (j+w.length)%b.period=(2*k+d)%b.period) :
    b.Extinct j w := by
  induction n using Nat.strong_induction_on generalizing j k w with
  | h n ih =>
    suffices ∀ (p q : List Bool), (j+(p++q).length)%b.period=(2*k+d)%b.period →
        Drains (b.fromPhase d) k (b.nodes j (p++q)) n → b.nodes (j+p.length) q=[] →
        b.Extinct j (p++q) from by
      simpa using this w [] (by simpa) (by simpa) rfl
    intro p
    clear phase run w
    induction p generalizing j with
    | nil =>
      intro q _ _ blank
      exact .blank blank
    | cons x p tail =>
      intro q ok hit blank
      rw [List.cons_append] at hit ok ⊢
      refine .tick ?_
      cases x with
      | false =>
        rw [List.append_assoc]
        refine tail (q++b.output j false) ?_ ?_ ?_
        · rw [← List.append_assoc]
          exact shift false j k ok
        · rw [← List.append_assoc,nodes_append b (j+1) (p++q)]
          simpa [nodes,output,nodes_append] using hit
        · rw [nodes_append,show j+1+p.length=j+(false::p).length by simp; omega,blank]
          simp [output]
      | true =>
        obtain ⟨m,rfl,next⟩ := Drains.cons_iff.mp hit
        exact ih m (by omega) (by rwa [active j k ok]) (shift true j k ok)

theorem long (b : Beacon) (q : List ℕ) : 3*b.period ≤ (b.initial q).length := by
  simp [initial]

private theorem read_input (b : Beacon) (q : List ℕ) (valid : ∀ i ∈ q, i<b.period)
    (t : ℕ) (aligned : b.period ∣ t) :
    b.nodes t (q.flatMap b.write)=q ∧ b.period ∣ (q.flatMap b.write).length := by
  induction q generalizing t with
  | nil => simp [nodes]
  | cons i q ih =>
    have low := valid i List.mem_cons_self
    have width : (b.write i).length=b.period := by simp [write,dot]; omega
    have off : (t+i)%b.period=i := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd aligned, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt low]
    have first : b.nodes t (b.write i)=[i] := by
      simp [write,dot,nodes_append,nodes,off]
    obtain ⟨tail,size⟩ := ih (fun j hj => valid _ (List.mem_cons_of_mem _ hj))
      (t+b.period) (dvd_add aligned (dvd_refl _))
    rw [List.flatMap_cons,nodes_append,first,List.length_append,width,tail]
    exact ⟨rfl,dvd_add (dvd_refl _) size⟩

theorem initial_nodes (b : Beacon) (q : List ℕ) (valid : ∀ i ∈ q, i<b.period) :
    b.nodes 0 (b.initial q)=q := by
  simp [initial,nodes_append,(b.read_input q valid 0 (dvd_zero _)).1]

theorem phase_iff (phase : (j+w.length)%b.period=(2*k+d)%b.period) :
    b.Extinct j w ↔ Ends (b.fromPhase d) k (b.nodes j w) :=
  ⟨fun h => reflect h phase,fun ⟨_,run⟩ => realize run phase⟩

theorem extinct_iff (phase : (j+w.length)%b.period=(2*k)%b.period) :
    b.Extinct j w ↔ Ends b.emit k (b.nodes j w) :=
  phase_iff (d := 0) phase

theorem initial_size (b : Beacon) (q : List ℕ) (valid : ∀ i ∈ q, i<b.period) :
    b.period ∣ (b.initial q).length := by
  rw [initial,List.length_append,List.length_replicate]
  exact dvd_add (b.read_input q valid 0 (dvd_zero _)).2 (dvd_mul_left _ _)

theorem initial_iff (b : Beacon) (q : List ℕ) (valid : ∀ i ∈ q, i<b.period) :
    b.Extinct 0 (b.initial q) ↔ Ends b.emit 0 q := by
  have start : (0+(b.initial q).length)%b.period=(2*0)%b.period := by
    simp [Nat.mod_eq_zero_of_dvd (b.initial_size q valid)]
  rw [extinct_iff start,initial_nodes _ _ valid]

end MatrixMortality.Echo.Beacon
