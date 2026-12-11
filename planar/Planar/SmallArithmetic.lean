import Planar.EmitMask

/-! Isolate each arithmetic call from its continuation. -/

namespace Planar.Small
open Mortality Mortality.Compiler FixedAllocation Tape ROM Store
open Planar.Network (A ariths point_nz play core_action core_witness)
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

private theorem ancient (a : A) {x : Atom} (ok : valid x) (outside : x.role≠.arith a) :
    Network.zone x.src≠.active a := by
  have h : ∀ a ∈ ariths, ∀ x ∈ list, x.role≠.arith a → Network.zone x.src≠.active a := by decide
  exact h a (by cases a <;> decide) x ((valid_iff x).1 ok) outside

private theorem grouped (a : A) (xs : List Atom) : ∃ (w : Block) (r : List Atom),
    xs=w.map (Atom.op a)++r ∧ ∀ (x : Atom) (tail : List Atom), r=x::tail → x.role≠.arith a := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons x xs ih =>
    by_cases active : x.role=.arith a
    · obtain ⟨l,rfl⟩ : ∃ l, x=.op a l := by
        cases x <;> simp [Atom.role] at active ⊢
        case rom r p => cases p <;> contradiction
        case op _ _ => exact active
      obtain ⟨w,r,hw,hr⟩ := ih
      exact ⟨l::w,r,congrArg (Atom.op a l :: ·) hw,hr⟩
    · exact ⟨[],x::xs,rfl,by rintro y r h;cases h;exact active⟩

theorem expand_ops (a : A) (w : Block) : expand (w.map (Atom.op a))=w := by
  induction w with | nil => rfl | cons l _ ih => exact congrArg (l::·) ih

private theorem arith_only {x : Atom} {a : A} (h : x.role=.arith a) : ∃ l,x=.op a l := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> contradiction
  case op b l => exact h

private theorem return_only {x : Atom} {a : A} (h : x.role=.returnTo a) : x=.back a := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> contradiction
  case back b => exact h

private theorem return_path {a : A} {n g : Nat} {w : List Atom} (p : Trace w (point a.output n n) g) :
    ∃ rest, 0<n ∧ rest.length<w.length ∧ Trace rest (point (phase .high) (n-1) (n-1)) g := by
  cases w with
  | nil => have eq := p.nilRole (ao a).2 (tagged _ _ _);rw [(ao a).1] at eq;contradiction
  | cons x xs =>
    have ⟨z,d⟩ := p.matching (ao a).2 (tagged _ _ _)
    rw [(ao a).1] at z
    obtain rfl := return_only z.symm
    cases n with
    | zero => norm_num [digit,Atom.digit] at d
    | succ n => exact ⟨xs,by omega,by simp,p.peel (shrink _ _ _) (point_nz _ _ _)⟩

private theorem arith_path {a : A} {n g : Nat} {ws : List Atom} (p : Trace ws (point a.input n n) g) :
    ∃ y rest, Address.run a.op n y ∧ 0<y ∧ rest.length<ws.length ∧ Trace rest (point (phase .high) (y-1) (y-1)) g := by
  cases ws with
  | nil => have h := p.nilRole (ai a).2 (tagged _ _ _);rw [(ai a).1] at h;contradiction
  | cons x xs =>
    have h := (p.matching (ai a).2 (tagged _ _ _)).1
    rw [(ai a).1] at h
    obtain ⟨l,rfl⟩ := arith_only h.symm
    obtain ⟨w,r,rfl,foreign⟩ := grouped a xs
    let b := l::w
    have over : WordOver a.locals b := by
      intro t ht
      apply (show valid (Atom.op a t) → t∈a.locals from id)
      apply p.ok; rcases List.mem_cons.mp ht with rfl | hm <;> simp [*]
    have validR (x) (hx : x∈r) := p.ok x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    have path : Network.Live (b++expand r) (point a.input n n) (point (phase .high) g g) := by
      have eq : expand (Atom.op a l::(w.map (Atom.op a)++r))=b++expand r := by
        change l::((w.map (Atom.op a)++r).flatMap Atom.word)=l::(w++expand r)
        rw [List.flatMap_append];exact congrArg (fun k => l::(k++expand r)) (expand_ops a w)
      exact eq ▸ p.live
    have parse (ph : Nat) (d : Int) (v : Vec2) (bound : ph<totalPhaseCount)
        (hz : Network.zone ph≠.active a) (tag : InPhaseAt codingPrime ph d v) (endEq : SameLine (play b (point a.input n n)) v) :=
      core_action bound hz tag over (List.cons_ne_nil _ _) ⟨path.prefix,endEq⟩
    have hy : ∃ y, Address.run a.op n y ∧ SameLine (play b (point a.input n n)) (point a.output y y) := by
      cases r with
      | nil =>
        exact parse (phase .high) _ _ (by decide) (by cases a <;> decide) (tagged _ _ _)
          (by simpa [expand] using path.action)
      | cons x xs =>
        have cut := path.inside.drop b.length
        simp only [List.drop_left,List.take_left] at cut
        have ok := validR x List.mem_cons_self
        exact parse x.src _ _ (layout ok).2 (ancient a ok (foreign x xs rfl)) (head_guard ok cut) (.refl _)
    obtain ⟨y,ev,act⟩ := hy
    obtain ⟨rest,pos,short,tail⟩ := return_path (a := a) (w := r) (n := y) ⟨validR,path.rest act (point_nz _ _ _)⟩
    exact ⟨y,rest,ev,pos,by simp;omega,tail⟩

private theorem grow_only {x : Atom} (h : x.role=.grow) : x=.start := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> contradiction
private theorem scan_only {x : Atom} (h : x.role=.growing) : x=.loop ∨ x=.finish := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> contradiction

private theorem grow_end {n z g : Nat} {w : List Atom} (p : Trace w (point Network.growScan z n) g) :
    ∃ rest,rest.length<w.length ∧ Trace rest (point A.two.output n n) g := by
  induction w generalizing z with
  | nil => exact False.elim ((by decide : role Network.growScan≠.bound .high) (p.nilRole (by decide) (tagged _ _ _)))
  | cons x xs ih =>
    obtain ⟨q,d⟩ := p.matching (by decide) (tagged _ _ _)
    rw [show role Network.growScan=.growing by decide] at q
    rcases scan_only q.symm with rfl | rfl
    · cases z with
      | zero => norm_num [digit,Atom.digit] at d
      | succ z =>
        obtain ⟨rest,short,end'⟩ := ih (p.peel (zero _ _ _ _) (point_nz _ _ _))
        exact ⟨rest,by simp;omega,end'⟩
    · cases z with
      | zero => exact ⟨xs,by simp,p.peel (marker _ _ _) (point_nz _ _ _)⟩
      | succ z => norm_num [digit,Atom.digit] at d

theorem invoke {o : Store.O} {n g : Nat} {w : List Atom} (p : Trace w (point (O.input o) n n) g) :
    ∃ y rest, o.exec n (y+1) ∧ rest.length<w.length ∧ Trace rest (point (phase .high) y y) g := by
  have ar (a : A) (h : Trace w (point a.input n n) g) := arith_path h
  have shrinkResult {rel : Nat → Prop} (h : ∃ y r, rel y ∧ 0<y ∧ r.length<w.length ∧
       Trace r (point (phase .high) (y-1) (y-1)) g) :
       ∃ y r, rel (y+1) ∧ r.length<w.length ∧ Trace r (point (phase .high) y y) g := by
    obtain ⟨y,r,ev,pos,short,after⟩ := h
    cases y with | zero => omega | succ y => exact ⟨y,r,ev,short,after⟩
  cases o with
  | half => exact shrinkResult (ar .half p)
  | third => exact shrinkResult (ar .third p)
  | two => exact shrinkResult (ar .two p)
  | three => exact shrinkResult (ar .three p)
  | hold | advance =>
    cases w with
    | nil => exact False.elim ((by decide : role Network.growSource≠.bound .high) (p.nilRole (by decide) (tagged _ _ _)))
    | cons x xs =>
      obtain ⟨q,d⟩ := p.matching (by decide) (tagged _ _ _)
      change role Network.growSource=x.role at q
      rw [show role Network.growSource=.grow by decide] at q
      obtain rfl := grow_only q.symm
      cases n with
      | zero => norm_num [digit,Atom.digit] at d
      | succ n =>
        obtain ⟨r,hr,h⟩ := grow_end (p.peel (Tape.grow _ _ n (2*C+1)) (point_nz _ _ _))
        obtain ⟨rest,_,short,after⟩ := return_path h
        rw [show n+1+(2*C+1)-1=n+1+2*C by omega] at after
        exact ⟨n+1+2*C,rest,by simp [Store.O.exec,Nat.add_assoc],by simp;omega,after⟩

end Planar.Small
