import MatrixMortality.Echo.Packet

/-!
# Loading a program from one mark

Number the nodes of a full binary tree in breadth-first order, starting
with 1. In a queue, deleting through node n−1 leaves nodes n through
2n−1. With m pairs to load, stop at n=2m. Each left child must have its
parent's parity, each right child the opposite. The parity of the number
of ones in the index supplies exactly those bits.
-/

namespace MatrixMortality.Echo.Plate
variable {α : Type} (p : Plate α)

/-- Parity forced at heap index n. -/
def color (n : ℕ) := (n.bits.count true)%2

theorem bit (n : ℕ) : color n < 2 := Nat.mod_lt _ (by decide)

theorem inherited (n : ℕ) :
    (color (n/2) + n%2)%2=color n := by
  obtain ⟨k,h⟩ : ∃ k, n=2*k ∨ n=2*k+1 := ⟨n/2,by omega⟩
  rcases h with rfl|rfl
  · by_cases zero : k=0
    · simp [zero,color]
    · rw [show 2*k/2=k by omega,color,color,Nat.bit0_bits k zero,List.count_cons]
      simp
  · rw [show (2*k+1)/2=k by omega,color,color,Nat.bit1_bits,List.count_cons]
    simp

/-- Below 3 modulo the packet period is reserved for temporary nodes. -/
theorem runway : 8≤p.span := by
  have := p.positive
  unfold span width
  omega

/-- A low address has room for the free correction and the adjacent sibling. -/
def Fits (w : List ℕ) := ∀ a ∈ w, a%2=0 ∧ a+8<p.span

/-- Row for the first child of node n. Leaf addresses come from the input. -/
def child (w : List ℕ) (n : ℕ) :=
  if n<w.length then p.span*n+color n else w.getI (n-w.length)+7*color n

/-- Table address assigned to node n. -/
def row (w : List ℕ) (n : ℕ) := p.child w (n/2)+n%2

/-- Recover an internal node's index from its row. -/
def index (i : ℕ) := 2*(i/p.span)+(i%p.span-color (i/p.span))

/-- The packet phase is the low address. -/
def low (i : ℕ) := i%p.span

/-- Period large enough to hold the whole temporary tree. -/
def capacity (w : List ℕ) := p.span*(w.length+1)

theorem fits_span (w : List ℕ) : p.span≤p.capacity w :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem capacity_pos (w : List ℕ) : 0<p.capacity w := p.span_pos.trans_le (p.fits_span w)

theorem capacity_even (w : List ℕ) : p.capacity w%2=0 := by
  rw [capacity,Nat.mul_mod,p.span_even]
  simp

variable {p} {w : List ℕ} {n : ℕ}

theorem internal (h : n<2*w.length) :
    p.index (p.row w n)=n ∧ p.low (p.row w n)<3 ∧
    p.row w n%2=color n ∧ (0<n → p.row w n≠0) := by
  have large := p.runway
  have small := bit (n/2)
  have form : p.row w n=p.span*(n/2)+(color (n/2)+n%2) := by
    rw [row,child,if_pos (by omega),add_assoc]
  have lo : color (n/2)+n%2<p.span := by omega
  have eq : p.low (p.row w n)=color (n/2)+n%2 := by
    rw [low,form,Nat.mul_add_mod,Nat.mod_eq_of_lt lo]
  have hi : p.row w n/p.span=n/2 := by
    rw [form,add_comm,Nat.add_mul_div_left _ _ p.span_pos,Nat.div_eq_of_lt lo,zero_add]
  refine ⟨?_,by omega,?_,?_⟩
  · rw [index,hi,← low,eq]
    omega
  · rw [form,Nat.add_mod,Nat.mul_mod,p.span_even]
    simpa using inherited n
  · intro pos zero
    rw [zero,Nat.zero_div] at hi
    rw [zero] at eq
    simp [low] at eq
    omega

theorem Fits.child (fit : p.Fits w) (h : n<2*w.length) :
    p.child w n%2=color n ∧ p.child w n+1<p.capacity w := by
  have c := bit n
  rw [Plate.child]
  split
  · rename_i early
    have le := Nat.mul_le_mul_left p.span (show n+1≤w.length by omega)
    rw [Nat.mul_succ] at le
    have large := p.runway
    rw [capacity,Nat.mul_succ,Nat.add_mod,Nat.mul_mod,p.span_even]
    simp
    omega
  · have slot : n-w.length<w.length := by omega
    have mem : w.getI (n-w.length)∈w := by
      rw [List.getI,List.getD_eq_getElem _ _ slot]
      exact List.getElem_mem _
    have := fit _ mem
    have := p.fits_span w
    omega

/-- Assign both children at once. -/
theorem children (p : Plate α) (w : List ℕ) (n : ℕ) :
    [p.row w (2*n),p.row w (2*n+1)]=[p.child w n,p.child w n+1] := by
  rw [row,row,show 2*n/2=n by omega,show (2*n+1)/2=n by omega,
    show 2*n%2=0 by omega,show (2*n+1)%2=1 by omega,add_zero]

theorem queue_step {f : Rule ℕ} (a : ℕ) (q : List ℕ) (k : ℕ) :
    Ends f k (a::q) ↔ Ends f (k+1) (q++f k a) := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨m,_,next⟩ := Drains.cons_iff.mp h
    exact ⟨m,next⟩
  · rintro ⟨m,h⟩
    exact ⟨m+1,.cons h⟩

theorem heap {f : Rule ℕ} (a : ℕ → ℕ) (pos : 0<n)
    (spawn : ∀ k, 0<k → k<n → f (k-1) (a k)=[a (2*k),a (2*k+1)]) :
    Ends f 0 [a 1] ↔ Ends f (n-1) ((List.range' n n).map a) := by
  induction n, pos using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [ih (fun k lo hi => spawn k lo (by omega)),show n+1-1=n by omega]
    conv => lhs; arg 3; rw [show List.range' n n=n::List.range' (n+1) (n-1) by
      conv => lhs; arg 2; rw [show n=n-1+1 by omega]
      rfl]
    rw [List.map_cons,queue_step,spawn n h (by omega),show n-1+1=n by omega]
    have split : List.range' (n+1) (n+1) = List.range' (n+1) (n-1) ++
        [2*n,2*n+1] := by
      have whole := List.range'_append_1 (s := n+1) (m := n-1) (n := 2)
      rw [show n+1+(n-1)=2*n by omega,show n-1+2=n+1 by omega] at whole
      exact whole.symm
    rw [split,List.map_append]
    rfl

end MatrixMortality.Echo.Plate
