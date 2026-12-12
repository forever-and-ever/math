import MatrixMortality.Echo.Beacon

/-!
# One packet per signal

A packet's parity corrections are arbitrary. Every representative of the
packet emits packets for exactly the same logical children. In particular
there is no need to recover or predict the corrections in later generations.
-/

namespace MatrixMortality.Echo.Plate
variable {α : Type}

/-- Consecutive node positions of a packet. -/
inductive Strip (p : Plate α) (s : Signal α) : ℕ → ℕ → List ℕ → Prop
  | nil (i : ℕ) : Strip p s i 0 []
  | cons {i n g : ℕ} {q : List ℕ} :
      g < 2 → Strip p s (i+1) n q → Strip p s i (n+1) (p.addr s i g :: q)

variable {p : Plate α} {s : Signal α} {i j k m n : ℕ} {v w : List ℕ}

theorem Strip.size (h : p.Strip s i n v) : v.length=n := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Strip.cut (h : p.Strip s i (m+n) v) :
    ∃ a b, v=a++b ∧ p.Strip s i m a ∧ p.Strip s (i+m) n b := by
  induction m generalizing i v with
  | zero => exact ⟨[],v,rfl,.nil _,by simpa using h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    cases h with
    | cons bit rest =>
      obtain ⟨a,b,rfl,left,right⟩ := ih rest
      exact ⟨_::a,b,rfl,.cons bit left,by rwa [show i+(m+1)=i+1+m by omega]⟩

/-- Initial packets can have all corrections zero. -/
def canonical (p : Plate α) (s : Signal α) :=
  (List.range' 0 p.width).map fun r => p.addr s r 0

theorem written (p : Plate α) (s : Signal α) :
    p.Strip s 0 p.width (p.canonical s) := by
  suffices ∀ n i, p.Strip s i n ((List.range' i n).map fun r => p.addr s r 0)
    from this _ _
  intro n
  induction n with
  | zero => exact fun i => .nil i
  | succ n ih => exact fun i => .cons (by decide) (ih (i+1))

/-- The child assigned to a half of a packet, possibly absent. -/
private def spray (p : Plate α) (k : ℕ) (child : Option α) (i n : ℕ) (q : List ℕ) : Prop :=
  match child with
  | none => q=[]
  | some a => p.Strip (a,offbeat k) (2*i) (2*n) q

variable (d : ℕ)

private theorem halfStep (t : Beat α) (k : ℕ)
    (slot : j=0 ∨ j=p.half) (room : i+n ≤ p.half)
    (h : p.Strip s (j+i) n v) :
    spray p k (t s.1 s.2)[if j=0 then 0 else 1]? i n
      (batch (p.scatter t d) (p.width*k+(j+i)) v) := by
  induction n generalizing i v with
  | zero =>
    cases h
    rw [batch]
    unfold spray
    split
    · rfl
    · exact .nil _
  | succ n ih =>
    cases h with
    | @cons _ _ g q bit tail =>
      have low : i<p.half := by omega
      have high : j+i<p.width := by unfold width; omega
      have rank : stripe (p.depth+1) (j+i)+i=stripe p.depth i+(j+i) := by
        obtain ⟨a,b⟩ := Stripe.top (d := p.depth) low
        rcases slot with rfl|rfl
        · simp [a]
        · unfold half
          omega
      have side : p.choose t s (stripe (p.depth+1) (j+i)) =
          (t s.1 s.2)[if j=0 then 0 else 1]? := by
        obtain ⟨a,b⟩ := p.upper low
        unfold choose
        rcases slot with rfl|rfl
        · simp [a]
        · simp [not_lt.mpr b, p.positive.ne']
      rw [show j+i+1=j+(i+1) by omega] at tail
      have next := ih (by omega : i+1+n≤p.half) tail
      let z := p.addr s (j+i) g
      let u := stripe (p.depth+1) (j+i)
      have fire : p.route t d z =
          (t s.1 s.2)[if j=0 then 0 else 1]?.map (p.offset (z+d) u) := by
        change (p.read z).bind _ = _
        rw [p.read_addr s (j+i) bit, Option.bind_some]
        exact congrArg (Option.map (p.offset (z+d) u)) side
      rw [batch,show p.width*k+(j+i)+1=p.width*k+(j+(i+1)) by omega]
      simp only [scatter,burst]
      rw [fire]
      cases child : (t s.1 s.2)[if j=0 then 0 else 1]? with
      | none =>
        rw [child] at next
        exact next
      | some x =>
        rw [child] at next
        have pair (e : ℕ) (b : e<2) := p.place k (z+d) i (j+i) x low rank high b
        change p.Strip (x,offbeat k) (2*(i+1)) (2*n) _ at next
        rw [show 2*(i+1)=2*i+1+1 by omega] at next
        simp only [Option.map_some,spray,List.cons_append,List.nil_append]
        have zero := pair 0 (by decide)
        simp only [Nat.add_zero] at zero
        erw [show 2*(n+1)=2*n+1+1 by omega, pair 1 (by decide), zero]
        exact .cons (by omega) (.cons (by omega) next)

/-- Concatenated packets, allowing any choice of the free corrections. -/
inductive Bundle (p : Plate α) : List (Signal α) → List ℕ → Prop
  | nil : Bundle p [] []
  | cons {s : Signal α} {q : List (Signal α)} {a b : List ℕ} :
      p.Strip s 0 p.width a → Bundle p q b → Bundle p (s::q) (a++b)

variable {q : List (Signal α)}

theorem Bundle.append {r : List (Signal α)} (x : p.Bundle q v) (y : p.Bundle r w) :
    p.Bundle (q++r) (v++w) := by
  induction x with
  | nil => exact y
  | cons h _ ih =>
    rw [List.append_assoc]
    exact .cons h ih

theorem Bundle.size (x : p.Bundle q v) : v.length=p.width*q.length := by
  induction x with
  | nil => simp
  | cons h _ ih => simp [ih,h.size,mul_add,Nat.add_comm]

private theorem batch_append (f : Rule ℕ) (k : ℕ) (a b : List ℕ) :
    batch f k (a++b) = batch f k a ++ batch f (k+a.length) b := by
  induction a generalizing k with
  | nil => simp [batch]
  | cons x xs ih =>
    simp only [List.cons_append,List.length_cons,batch,ih,List.append_assoc]
    rw [show k+1+xs.length=k+(xs.length+1) by omega]

private theorem join (r : List α) (short : r.length ≤ 2) (k : ℕ)
    (a : spray p k r[0]? 0 p.half v) (b : spray p k r[1]? 0 p.half w) :
    p.Bundle (r.map (·,offbeat k)) (v++w) := by
  match r with
  | [] =>
    have x : v=[] := a
    have y : w=[] := b
    subst v w
    exact .nil
  | [x] =>
    have y : w=[] := b
    subst w
    exact .cons a .nil
  | [x,y] =>
    have tail : p.Bundle [(y,offbeat k)] (w++[]) := .cons b .nil
    exact .cons a (by simpa using tail)
  | _::_::_::_ => simp at short

private theorem one (t : Beat α) (small : ∀ a b, (t a b).length≤2) (k : ℕ)
    (h : p.Strip s 0 p.width v) :
    p.Bundle (direct (stamp t) k s) (batch (p.scatter t d) (p.width*k) v) := by
  have cut : p.Strip s 0 (p.half+p.half) v := by simpa [width,two_mul] using h
  obtain ⟨a,b,rfl,left,right⟩ := cut.cut
  have lo := halfStep d t k (j := 0) (i := 0) (.inl rfl) (by omega : 0+p.half≤p.half) left
  have hi := halfStep d t k (j := p.half) (i := 0) (.inr rfl)
    (by omega : 0+p.half≤p.half) (by simpa using right)
  simp only [if_true, Nat.add_zero] at lo
  simp only [if_neg p.positive.ne', Nat.add_zero] at hi
  rw [batch_append,left.size]
  exact join _ (small s.1 s.2) _ lo hi

theorem Bundle.emit (t : Beat α) (small : ∀ a b, (t a b).length≤2) (k : ℕ)
    (h : p.Bundle q v) :
    p.Bundle (batch (direct (stamp t)) k q) (batch (p.scatter t d) (p.width*k) v) := by
  induction h generalizing k with
  | nil => exact .nil
  | cons head _ ih =>
    rw [batch,batch_append,head.size,← Nat.mul_succ]
    exact (one d t small k head).append (ih (k+1))

theorem Bundle.reflect (t : Beat α) (small : ∀ a b, (t a b).length≤2)
    (h : p.Bundle q v) (hit : Drains (p.scatter t d) (p.width*k) v n) :
    Ends (direct (stamp t)) k q := by
  induction n using Nat.strong_induction_on generalizing k q v with
  | h n ih =>
    by_cases empty : q=[]
    · subst q
      exact ⟨0,.nil _⟩
    have pos : 0 < v.length := by
      rw [h.size]
      exact Nat.mul_pos (by have := p.positive; unfold width; omega)
        (List.length_pos_of_ne_nil empty)
    obtain ⟨m,cost,rest⟩ := Drains.round.mp hit
    rw [h.size,← Nat.mul_add] at rest
    exact Ends.round.mpr (ih m (by omega) (h.emit d t small k) rest)

theorem Bundle.realize (t : Beat α) (small : ∀ a b, (t a b).length≤2)
    (h : p.Bundle q v) (hit : Drains (direct (stamp t)) k q n) :
    Ends (p.scatter t d) (p.width*k) v := by
  induction n using Nat.strong_induction_on generalizing k q v with
  | h n ih =>
    by_cases empty : q=[]
    · have nil : v=[] := List.length_eq_zero_iff.mp (by simp [h.size,empty])
      subst v
      exact ⟨0,.nil _⟩
    have pos := List.length_pos_of_ne_nil empty
    obtain ⟨m,cost,rest⟩ := Drains.round.mp hit
    rw [Ends.round,h.size,← Nat.mul_add]
    exact ih m (by omega) (h.emit d t small k) rest

theorem run_iff (p : Plate α) (t : Beat α) (small : ∀ a b, (t a b).length≤2)
    (q : List (Signal α)) :
    Ends (p.scatter t d) 0 (q.flatMap p.canonical) ↔ Ends (direct (stamp t)) 0 q := by
  have code : p.Bundle q (q.flatMap p.canonical) := by
    induction q with
    | nil => exact .nil
    | cons a _ ih => exact .cons (p.written a) ih
  rw [← Nat.mul_zero p.width]
  constructor
  · rintro ⟨_,run⟩
    simpa using code.reflect d t small run
  · rintro ⟨_,run⟩
    simpa using code.realize d t small run

theorem exact_run (p : Plate α) (t : Beat α) (small : ∀ a b, (t a b).length≤2)
    (q : List (Signal α)) :
    Ends (p.board t).emit 0 (q.flatMap p.canonical) ↔ Ends (direct (stamp t)) 0 q :=
  p.run_iff 0 t small q

end MatrixMortality.Echo.Plate
