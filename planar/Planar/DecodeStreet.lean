import Planar.Settlement

/-!
# Decoding a walk through the table

The cursor records the simulated computation that justifies the
current column. An unfinished crossing already specifies its destination;
leaving that crossing necessarily writes the specified key.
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

/-- An arithmetic result waiting to be installed, or the final destination. -/
def Ready (x d : Nat) : Prop :=
  (d=goal ∧ Run x 1) ∨
    ∃ r s y, s≤278 ∧ d=key r s ∧ Effect r x y ∧ Run y s

variable {x l c y j d n m s i : Nat}

theorem Ready.large (h : Ready x d) : 240000 ≤ d := by
  rcases h with ⟨rfl,_⟩|⟨r,_,_,hs,rfl,_⟩
  · decide
  · exact (key_bound r hs).1

private theorem write (request : Request x s d) (run : Run x s) : Ready x d := by
  rcases request with ⟨rfl,endAt⟩|⟨e,he,r,op,tests,⟨u,exec⟩,rfl⟩
  · exact .inl ⟨rfl,run.trans (Tests.realize endAt)⟩
  · exact .inr ⟨r,_,u,(Network.bounds he).2.1,rfl,effect op exec,
      (run.trans (Tests.realize tests)).tail ⟨e,he,rfl,rfl,exec⟩⟩

/-- Justification of a reached physical position. -/
inductive Cursor : Nat → Nat → Nat → Prop
  | reading {x l q : Nat} (high : l%4=0) (bound : q≤278) (run : Run x q) :
      Cursor x l (input q)
  | editing {x l c i s d : Nat} (slot : l=8*i+3 ∨ l=8*i+2)
      (gate : Open x i s d) (job : Ready x d) : Cursor x l c
  | keyed {x l d : Nat} (slot : l%4=0 ∨ l%8=1) (job : Ready x d) : Cursor x l d

private theorem row (state : Cursor x l c) (p : Site x l c) (q : Site x (l+4) c) :
    Cursor x (l+4) c := by
  have high : l%4=0 := by have := p.lanes; have := q.lanes; omega
  cases state with
  | reading _ bound run => exact .reading (by omega) bound run
  | editing lane _ _ => omega
  | keyed _ ready => exact .keyed (.inl (by omega)) ready

private theorem column (state : Cursor x l c) (p : Site x l c) (q : Site x l (c+1)) :
    Cursor x l (c+1) := by
  have middle : l%8=2 := by
    by_contra wrong
    have := p.even wrong
    have := q.even wrong
    omega
  cases state with
  | reading high _ _ => omega
  | editing slot gate job => exact .editing slot gate job
  | keyed slot _ => omega

private theorem entry (h : (l+1)%4=0) (p : Site x l c) :
    ∃ i q d, l=8*i+3 ∧ Open x i q d ∧ c=input q := by
  have slot : l=8*(l/8)+3 := by have := p.lanes; omega
  obtain ⟨q,d,gate,src⟩ := p.enter _ slot
  exact ⟨_,q,d,slot,gate,src⟩

private theorem descend (state : Cursor x (l+1) c) (p : Site x l c) : Cursor x l c := by
  cases state with
  | reading high _ run =>
    obtain ⟨i,s,d,slot,gate,src⟩ := entry high p
    have eq := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) (Nat.add_left_cancel src)
    exact .editing (.inl slot) gate (write gate.enabled (eq ▸ run))
  | @editing _ i _ _ slot gate job =>
    rcases slot with first|second
    · exact .editing (.inr (by omega)) gate job
    · obtain ⟨_,other⟩ := p.leave i (by omega)
      exact .keyed (.inr (by omega)) ((gate.unique other).2 ▸ job)
  | keyed slot job =>
    rcases slot with high|lower
    · obtain ⟨_,_,_,_,gate,src⟩ := entry high p
      have small := input_bound gate.small
      have large := job.large
      omega
    · exact .keyed (.inl (by omega)) job

private theorem dispatch {r : Ratio} (state : Cursor x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (act : Call r n m) : Cursor y j d := by
  rcases forced a p b q act with ⟨high,rfl⟩|⟨s,hs,slot,code,rfl,rfl,update⟩
  · exact .reading high le_rfl (reset y)
  cases state with
  | reading _ bound _ =>
    have small := input_bound bound
    have large := key_bound r hs
    omega
  | editing whereAt _ _ => unfold last at slot; omega
  | keyed _ job =>
    rcases job with ⟨rfl,_⟩|⟨o,v,z,hv,rfl,old,run⟩
    · have := key_bound r hs; unfold goal at code; omega
    · obtain ⟨rfl,rfl⟩ := key_unique hv hs code
      obtain rfl := old.unique update
      exact .reading rfl hs run

theorem advance (state : Cursor x l c)
    (a : Code n x l c) (p : Site x l c) (b : Code m y j d) (q : Site y j d)
    (move : Move program.board n m) : Cursor y j d := by
  cases move with
  | slide e _ eq =>
    obtain ⟨rfl,shift⟩ := slide_decode a p b q eq
    cases e with
    | true => obtain ⟨rfl,rfl⟩ := shift; exact descend state q
    | false => obtain ⟨rfl,rfl⟩ := shift; exact column state p q
  | grow =>
    obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩⟩ := rise_decode a p b q
    · exact row state p q
    · exact .reading rfl le_rfl (reset _)
  | contract _ _ _ eq bill => exact dispatch state a p b q (move_cut eq bill)

private theorem track (run : Reaches program.Step n m)
    (source : Code n 0 0 (input 278)) (p : Site 0 0 (input 278)) :
    ∃ x l c, Code m x l c ∧ Site x l c ∧ Cursor x l c := by
  induction run with
  | refl => exact ⟨_,_,_,source,p,.reading rfl le_rfl (.refl _)⟩
  | tail _ step ih =>
    obtain ⟨x,l,c,a,h,cursor⟩ := ih
    obtain ⟨op,y,j,d,b,q⟩ := step
    exact ⟨y,j,d,b,q,advance cursor a h b q op⟩

theorem decode (run : Reaches program.Step n m)
    (source : Code n 0 0 (input 278)) (p : Site 0 0 (input 278))
    (target : Code m y last goal) (q : Site y last goal) : Run y 1 := by
  obtain ⟨x,l,c,a,site,cursor⟩ := track run source p
  obtain ⟨rfl,seat,col⟩ := a.unique site target q
  cases cursor with
  | reading _ b _ => have := input_bound b; unfold goal at col; omega
  | editing slot _ _ => unfold last at seat; omega
  | keyed _ job =>
    rw [col] at job
    rcases job with ⟨_,run⟩|⟨r,_,_,b,eq,_⟩
    · exact run
    · have := key_bound r b; unfold goal at eq; omega

end Planar.Street
