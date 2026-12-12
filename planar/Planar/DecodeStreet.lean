import Planar.Settlement

/-!
# Decoding a walk through the comb

Only the last step onto the answer column can change the label during a
translation. Every arithmetic departure from a tooth authenticates a request.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

/-- A path of the original reversed counter program. -/
abbrev Run (x q : Nat) :=
  Reaches (OneCounter.Step fixedProgram) zeroHaltConfiguration ⟨q,x⟩

private theorem reset (x : Nat) : Run x 278 := by
  induction x with
  | zero => exact .refl _
  | succ x ih => exact .tail ih (cleanup x)

variable {x l c y j d n m s t : Nat}

/-- Geometric information needed for the two translations. -/
private theorem position (h : Road x s l c) :
    s≤278 ∧ ((c=input s ∧ (l≤row s ∨ s=278)) ∨
      (l=row s ∧ input s≤c ∧ c<goal ∧ (c+1=goal → Tests x s 1)) ∨
      (l=row s+1 ∧ 4000≤c ∧ c≤35060 ∧ 2 ∣ c) ∨ (c=goal ∧ s=1)) := by
  cases h with
  | inputLine small top => exact ⟨small,.inl ⟨rfl,top⟩⟩
  | bar small lo hi endAt => exact ⟨small,.inr (.inl ⟨rfl,lo,hi,endAt⟩)⟩
  | tooth small gate => exact ⟨small,.inr (.inr (.inl ⟨rfl,gate.bound⟩))⟩
  | answer => exact ⟨by decide,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩

private theorem up (a : Road x s l c) (b : Road x t (l+1) c) : s=t := by
  have left := position a
  have right := position b
  unfold input row goal at left right
  omega

private theorem across (a : Road x s l c) (b : Road x t l (c+1)) : Tests x s t := by
  have left := position a
  have right := position b
  unfold input row goal at left right
  by_cases same : s=t
  · rw [same]; exact .refl _
  have stop : t=1 := by omega
  rw [stop]
  rcases left.2 with line|⟨_,_,_,test⟩|tooth|done
  · omega
  · exact test (by omega)
  · omega
  · omega

/-- The current table position carries a reachable label. -/
def Cursor (x l c : Nat) := ∃ s, Road x s l c ∧ Run x s

private theorem resetAt (x l : Nat) : Cursor x l (input 278) :=
  ⟨278,.inputLine le_rfl (.inr rfl),reset x⟩

private theorem take_call {r : Ratio} (req : Request x s (key r t)) (small : t≤278)
    (run : Run x s) (update : Effect r x y) : Run y t := by
  obtain ⟨e,he,p,op,tests,⟨z,fire⟩,eq⟩ := req
  obtain ⟨rfl,same⟩ := key_unique small (Network.bounds he).2.1 eq
  obtain rfl := update.unique (effect op fire)
  rw [same]
  exact (run.trans (Tests.realize tests)).tail ⟨e,he,rfl,rfl,fire⟩

private theorem dispatch {r : Ratio} (state : Cursor x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (act : Call r n m) : Cursor y j d := by
  rcases forced a p b q act with rfl|⟨t,ht,notRow,code,low,rfl,update⟩
  · exact resetAt _ _
  refine ⟨t,.inputLine ht (.inl (by unfold row; omega)),?_⟩
  obtain ⟨s,road,run⟩ := state
  have bounds := key_bound r ht
  cases road with
  | inputLine small => have := input_bound small; omega
  | bar => exact False.elim (notRow _ rfl)
  | tooth _ req => exact take_call (code ▸ req) ht run update
  | answer => unfold goal at code; omega

theorem advance (state : Cursor x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (move : Move program.board n m) : Cursor y j d := by
  cases move with
  | slide _ eq =>
    obtain ⟨rfl,rfl,rfl⟩ := slide_decode a p b q eq
    obtain ⟨s,h,run⟩ := state
    obtain ⟨_,t,k⟩ := q
    exact ⟨t,k,run.trans (Tests.realize (across h k))⟩
  | grow =>
    obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := rise_decode a p b q
    · obtain ⟨s,h,run⟩ := state
      obtain ⟨_,t,k⟩ := q
      exact ⟨t,k,up h k ▸ run⟩
    · exact resetAt _ _
  | contract _ _ _ eq bill => exact dispatch state a p b q (move_cut eq bill)

private theorem track (run : Reaches program.Step n m)
    (source : Code n 0 0 (input 278)) (p : Site 0 0 (input 278)) :
    ∃ x l c, Code m x l c ∧ Site x l c ∧ Cursor x l c := by
  induction run with
  | refl => exact ⟨_,_,_,source,p,resetAt _ _⟩
  | tail _ step ih =>
    obtain ⟨x,l,c,a,h,cursor⟩ := ih
    obtain ⟨op,y,j,d,b,q⟩ := step
    exact ⟨y,j,d,b,q,advance cursor a h b q op⟩

theorem decode (run : Reaches program.Step n m)
    (source : Code n 0 0 (input 278)) (p : Site 0 0 (input 278))
    (target : Code m y last goal) (q : Site y last goal) : Run y 1 := by
  obtain ⟨x,l,c,a,site,cursor⟩ := track run source p
  obtain ⟨rfl,seat,col⟩ := a.unique site target q
  obtain ⟨s,road,done⟩ := cursor
  have layout := position road
  unfold input goal at layout
  unfold goal at col
  have : s=1 := by omega
  exact this ▸ done

end Planar.Street
