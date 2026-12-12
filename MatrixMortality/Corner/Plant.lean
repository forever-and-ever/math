import MatrixMortality.Corner.Tree

/-!
# Two uses of the firing table

Rows below three modulo the packet period are never packet addresses.
They hold the temporary tree. All other rows are periodic copies of the
packet table, retimed by the initial offset and the duration of the tree.
-/

namespace MatrixMortality.Echo.Plate

/-- Subtract the accumulated correction for a tape starting one cell late. -/
def rewind (m k v : ℕ) := (m+v-(2*k+1)%m)%m

theorem rewound {m : ℕ} (pos : 0<m) (k v : ℕ) :
    (2*k+1+rewind m k v)%m=v%m := by
  have rem := Nat.mod_lt (2*k+1) pos
  rw [rewind,Nat.add_mod_mod,Nat.add_mod (2*k+1),Nat.add_mod_mod,
    Nat.add_sub_of_le (by omega),Nat.add_mod_left]

theorem opposite {m : ℕ} (pos : 0<m) (even : m%2=0) (k i v : ℕ) (par : v%2=i%2) :
    (i+rewind m k v)%2=1 := by
  have same := congrArg (·%2) (rewound pos k v)
  have div := Nat.dvd_of_mod_eq_zero even
  rw [Nat.mod_mod_of_dvd _ div,Nat.mod_mod_of_dvd _ div] at same
  omega

variable {α : Type} (p : Plate α) (t : Beat α) (w : List ℕ)

/-- Number of deletions before the first encoded letter. -/
def delay (w : List ℕ) := 2*w.length-1

/-- Choose the parity of a temporary row even for a malformed input. -/
def firstChild (i : ℕ) := 2*(p.child w (p.index i)/2)+i%2

/-- The two tables occupy disjoint residue classes. -/
noncomputable def target (i : ℕ) :=
  if i=0 then some 1
  else if p.low i<3 then
    some (rewind (p.capacity w) (p.index i-1) (p.firstChild w i))
  else (p.route t 1 (p.low i)).map (rewind p.span (delay w))

/-- The complete physical program. -/
noncomputable def plant : Beacon where
  period := p.capacity w
  pos := p.capacity_pos w
  even := p.capacity_even w
  fire := p.target t w
  safe := by
    intro i j act
    rw [target] at act
    split at act
    · rename_i zero
      have one : j=1 := (Option.some.inj act).symm
      have := p.runway
      have := p.fits_span w
      omega
    split at act
    · have eq := Option.some.inj act
      rw [← eq]
      exact ⟨Nat.mod_lt _ (p.capacity_pos w),opposite (p.capacity_pos w) (p.capacity_even w)
        _ _ _ (by unfold firstChild; omega)⟩
    obtain ⟨z,val,rfl⟩ := Option.map_eq_some_iff.mp act
    obtain ⟨v,_,out⟩ := Option.bind_eq_some_iff.mp val
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp out
    have parity := (p.offset_safe (p.low i+1) v.2 x).2
    have same : p.low i%2=i%2 := Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero p.span_even)
    exact ⟨(Nat.mod_lt _ p.span_pos).trans_le (p.fits_span w),
      opposite p.span_pos p.span_even _ _ _ (by omega)⟩

theorem first_fires : (p.plant t w).fire 0=some 1 := by simp [plant,target]

theorem tree_step (fit : p.Fits w) (n : ℕ) (pos : 0<n) (small : n<2*w.length) :
    (p.plant t w).fromPhase 1 (n-1) (p.row w n)=[p.row w (2*n),p.row w (2*n+1)] := by
  obtain ⟨idx,lo,par,nz⟩ := p.internal small
  obtain ⟨phase,bound⟩ := fit.child small
  have first : p.firstChild w (p.row w n) = p.child w n := by
    rw [firstChild,idx,par]
    omega
  have act : (p.plant t w).fire (p.row w n)=some
      (rewind (p.capacity w) (n-1) (p.child w n)) := by
    change p.target t w _=_
    rw [target,if_neg (nz pos),if_pos lo,idx,first]
  rw [p.children]
  have back := rewound (p.capacity_pos w) (n-1) (p.child w n)
  rw [Nat.mod_eq_of_lt (show p.child w n<p.capacity w by omega)] at back
  simp only [Beacon.fromPhase,burst,act]
  change [(_ : ℕ)%p.capacity w, _%p.capacity w]=_
  rw [back,← Nat.mod_add_mod,back,Nat.mod_eq_of_lt bound]

/-- What remains of the tree is exactly the requested list of packets. -/
def leaves := (List.range' (2*w.length) (2*w.length)).map (p.row w)

theorem load (fit : p.Fits w) (live : w≠[]) :
    Ends ((p.plant t w).fromPhase 1) 0 [1] ↔
    Ends ((p.plant t w).fromPhase 1) (delay w) (p.leaves w) := by
  have pos := List.length_pos_of_ne_nil live
  have tree := heap (p.row w) (show 0<2*w.length by omega) (p.tree_step t w fit)
  have root : p.row w 1=1 := by simp [row,child,color,pos]
  rwa [root] at tree

theorem project (k i : ℕ) (valid : 3≤p.low i) :
    (((p.plant t w).fromPhase 1 (delay w+k) i).map p.low) =
    p.scatter t 1 k (p.low i) := by
  have zero : i≠0 := by intro h; simp [low,h] at valid
  have act : (p.plant t w).fire i=(p.route t 1 (p.low i)).map (rewind p.span (delay w)) := by
    simp [plant,target,zero,not_lt.mpr valid]
  simp only [Beacon.fromPhase,scatter,burst,act]
  cases p.route t 1 (p.low i) with
  | none => rfl
  | some v =>
    have div : p.span∣(p.plant t w).period := dvd_mul_right _ _
    have reduce (s : ℕ) :
        p.low ((2*(delay w+k)+1+rewind p.span (delay w) v+s)%(p.plant t w).period) =
          (2*k+v+s)%p.span := by
      rw [low,Nat.mod_mod_of_dvd _ div,
        show 2*(delay w+k)+1+rewind p.span (delay w) v+s=
          2*delay w+1+rewind p.span (delay w) v+(2*k+s) by omega,
        ← Nat.mod_add_mod,rewound p.span_pos,Nat.mod_add_mod,
        show v+(2*k+s)=2*k+v+s by omega]
    exact congrArg₂ List.cons (by simpa using reduce 0) (congrArg (· :: []) (reduce 1))

end MatrixMortality.Echo.Plate
