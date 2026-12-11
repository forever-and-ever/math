import Planar.Layout

namespace Planar.Network
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
open Mortality Mortality.Compiler Mortality.OneCounter Mortality.PeriodicCode
open FixedAllocation FixedForward Tape

private theorem full_word {a : A} {n ph : Nat} {d : Int} {endpoint : Vec2} {w : Block}
    (bound : ph < totalPhaseCount) (foreign : zone ph ≠ .active a)
    (tag : InPhaseAt codingPrime ph d endpoint) (over : WordOver (edgeAlphabet a.idx a.edge) w)
    (hn : w ≠ []) (live : Live w (phaseAffine a.input (unaryCode codingPrime n)) endpoint) :
    ∃ y, a.edge.instruction.evaluate n = some y ∧ w=edgeWord a.idx a.edge n y := by
  have sep (i : Nat) (hi : i<a.cost) : privatePhase a.idx i ≠ ph :=
    fun eq => foreign (eq ▸ private_zone a i hi)
  cases a with
  | half =>
    obtain ⟨y,suf,hy,hw,hs,hl,_⟩ := PortGlobalOddHalving.localOddHalvingWord_forced_to_endpoint
      (indexed A.half) rfl bound sep tag over hn live.inside live.action
    have nil := GlobalParserBasics.localWord_from_target_empty (indexed A.half) (by decide) hs hl
    exact ⟨y, Instruction.evaluate_divideTwoOdd_iff.mpr hy, by simpa [nil] using hw⟩
  | third =>
    exact PortGlobalTernaryDivision.localTernaryWord_unique (indexed A.third) rfl
      bound sep tag over hn live.action
  | two =>
    exact PortGlobalContractions.localContractTwoWord_unique (indexed A.two) rfl
      bound sep tag over hn live.action
  | three =>
    exact PortGlobalContractions.localContractThreeWord_unique (indexed A.three) rfl
      bound sep tag over hn live.action

theorem core_action {a : A} {n ph : Nat} {d : Int} {endpoint : Vec2} {w : Block}
    (bound : ph < totalPhaseCount) (foreign : zone ph ≠ .active a)
    (tag : InPhaseAt codingPrime ph d endpoint) (over : WordOver a.locals w)
    (hn : w ≠ []) (live : Live w (point a.input n n) endpoint) :
    ∃ y, Address.run a.op n y ∧ SameLine (play w (point a.input n n)) (point a.output y y) := by
  let can := canonical a.input n
  have lifted : Live w (phaseAffine a.input (unaryCode codingPrime n)) endpoint :=
    ⟨live.inside.of_sameLine (by decide) (Vec2.affine_nonzero _) can.symm,
      (physicalWordAction_preserves_sameLine _ w can).symm.trans live.action⟩
  obtain ⟨y,ev,rfl⟩ := full_word bound foreign tag
    (fun l hl => retain_sub (supported a) (over l hl)) hn lifted
  exact ⟨y, by cases a <;> exact ev,
    (physicalWordAction_preserves_sameLine _ _ can).trans
      ((edgeWord_correct _ _ _ _ (supported a) ev).trans (canonical _ _).symm)⟩

theorem core_witness {a : A} {x y : Nat} (hx : 4 ≤ x) (hy : 4 ≤ y) (ev : Address.run a.op x y) :
    ∃ w, WordOver a.locals w ∧ SameLine (play w (point a.input x x)) (point a.output y y) := by
  have eval : a.edge.instruction.evaluate x = some y := by cases a <;> exact ev
  exact ⟨_, retain_complete _ _ _ _ (supported a) eval hx hy,
    (physicalWordAction_preserves_sameLine _ _ (canonical _ _)).trans
      ((edgeWord_correct _ _ _ _ (supported a) eval).trans (canonical _ _).symm)⟩

theorem group_front (a : A) (xs : List Atom) :
    ∃ (w : Block) (rest : List Atom), xs = w.map (Atom.localOp a) ++ rest ∧
      ∀ (y : Atom) (r : List Atom), rest=y::r → y.zone ≠ .active a := by
  induction xs with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons x xs ih =>
    by_cases active : x.zone = .active a
    · obtain ⟨l,rfl⟩ : ∃ l, x=.localOp a l := by cases x <;> simp [Atom.zone] at active ⊢; exact active
      obtain ⟨w,r,hw,hr⟩ := ih
      exact ⟨l::w,r,congrArg (Atom.localOp a l :: ·) hw,hr⟩
    · exact ⟨[],x::xs,rfl, by rintro y r h; cases h; exact active⟩

theorem expand_core (a : A) (w : Block) : expand (w.map (Atom.localOp a)) = w := by
  induction w with
  | nil => rfl
  | cons l w ih => exact congrArg (l::·) ih

theorem consume_core {a : A} {n finalN : Nat} {l : PhysicalTemplate} {tail : List Atom}
    (ok : ∀ x ∈ Atom.localOp a l :: tail, Admitted x)
    (live : Live (expand (.localOp a l::tail)) (point a.input n n) (point root finalN finalN)) :
    ∃ y rest, Address.run a.op n y ∧ rest.length < (.localOp a l::tail).length ∧
      (∀ x ∈ rest, Admitted x) ∧ Live (expand rest) (point a.output y y) (point root finalN finalN) := by
  obtain ⟨w,rest,ht,outside⟩ := group_front a tail
  subst tail
  let b := l::w
  have over : WordOver a.locals b := by
    intro t ht
    have mem : Atom.localOp a t ∈ Atom.localOp a l :: (w.map (Atom.localOp a) ++ rest) := by
      rcases List.mem_cons.mp ht with rfl | h
      · simp
      · simp [h]
    cases ok _ mem; assumption
  have valid (x) (hx : x ∈ rest) := ok x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have path : Live (b++expand rest) (point a.input n n) (point root finalN finalN) := by
    have eq : expand (Atom.localOp a l::(w.map (Atom.localOp a) ++ rest)) = b ++ expand rest := by
      change l :: ((w.map (Atom.localOp a) ++ rest).flatMap Atom.word) = l :: (w ++ expand rest)
      rw [List.flatMap_append]
      exact congrArg (fun b => l :: (b ++ expand rest)) (expand_core a w)
    exact eq ▸ live
  have find (ph : Nat) (d : Int) (v : Vec2) (bound : ph<totalPhaseCount) (hz : zone ph ≠ .active a)
      (tag : InPhaseAt codingPrime ph d v) (reached : SameLine (play b (point a.input n n)) v) :=
    core_action bound hz tag over (List.cons_ne_nil _ _) ⟨path.prefix, reached⟩
  have parsed : ∃ y, Address.run a.op n y ∧ SameLine (play b (point a.input n n)) (point a.output y y) := by
    cases rest with
    | nil =>
      exact find root _ _ (by decide) (by cases a <;> decide) (tagged root _ _)
        (by simpa [expand] using path.action)
    | cons x xs =>
      obtain ⟨first,r,hw,hs,hd⟩ := nonempty (valid x (by simp))
      have cut := path.inside.drop b.length
      simp only [List.drop_left, List.take_left] at cut
      have front : AllStatesLocal codingPrime (first::(r++expand xs)) (play b (point a.input n n)) := by
        simpa only [expand, List.flatMap_cons, hw, List.cons_append] using cut
      exact find first.sourcePhase first.digit _ (hs ▸ (checked (valid x (by simp))).2)
        (by rw [hs,(checked (valid x (by simp))).1]; exact outside x xs rfl)
        (start_tag hd front) (.refl _)
  obtain ⟨y,ev,act⟩ := parsed
  exact ⟨y,rest,ev,by simp,valid,path.rest act (point_nz _ _ _)⟩

end Planar.Network
