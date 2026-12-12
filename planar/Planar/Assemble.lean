import Planar.History

/-!
# Assembling unrestricted products

A run keeps the deletions since its last change of coordinates in reserve.
When a guard matches, cut its bits off that reserve and include them in the
next matrix. The final six deletions are instead omitted: their source is
the boundary line.
-/

namespace Planar.Sieve
open Mortality Compiler Tape

/-- Action of ordinary bit deletions. -/
def readBits : List Bool → Vec2 → Vec2
  | [],v => v
  | b::l,v => readBits l ((Pipe.cut (dye b)).act v)

theorem read_append (l h : List Bool) (v : Vec2) :
    readBits (l++h) v=readBits h (readBits l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih => rw [List.cons_append,readBits,ih,readBits]

theorem read_action (l : List Bool) (p : Pipe) (v : Vec2) :
    (Pipe.read (l.map dye) p).act v=p.act (readBits l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons b l ih => rw [List.map_cons,Pipe.read,Pipe.chain_act,ih,readBits]

theorem read_same (l : List Bool) {v w : Vec2} (eq : SameLine v w) :
    SameLine (readBits l v) (readBits l w) := by
  induction l generalizing v w with
  | nil => exact eq
  | cons b l ih => exact ih ((Pipe.cut _).congruent eq)

private theorem cancel_digit (b : Bool) {v w : Vec2}
    (eq : SameLine ((Pipe.cut (dye b)).act v) ((Pipe.cut (dye b)).act w)) : SameLine v w := by
  obtain ⟨s,hs,eq⟩ := eq
  obtain ⟨x,y⟩ := v
  obtain ⟨a,c⟩ := w
  simp only [Pipe.cut,Pipe.act,deletion,IntMatrix2.cast,Matrix2.apply,Vec2.scale,
    Vec2.mk.injEq] at eq
  push_cast at eq
  have low : (codingPrime : Rat)≠0 := by decide
  have bottom : y=s*c := by
    refine mul_left_cancel₀ low ?_
    linear_combination eq.2
  refine ⟨s,hs,?_⟩
  simp only [Vec2.scale,Vec2.mk.injEq]
  exact ⟨by linear_combination eq.1+(dye b : Rat)*bottom,bottom⟩

theorem read_cancel (l : List Bool) {v w : Vec2}
    (eq : SameLine (readBits l v) (readBits l w)) : SameLine v w := by
  induction l generalizing v w with
  | nil => exact eq
  | cons b l ih => exact cancel_digit b (ih eq)

namespace Test
variable {t : Test} {n : Nat} {v w z : Vec2} {h l : List Bool}

theorem prefix_bits (l : List Bool) (v : Vec2)
    (win : (t.run (h++l) (readBits l v)).succeeds) : (t.run h v).succeeds := by
  induction l generalizing h v with
  | nil => simpa only [List.append_nil,readBits] using win
  | cons b l ih =>
    rw [← List.singleton_append,← List.append_assoc] at win
    exact write b (ih _ win)

theorem extend {n : Nat} {h : List Bool} {v : Vec2} (run : Hit t n h v) (l : List Bool) :
    Hit t n (l++h) v := by
  induction run generalizing l with
  | done p line => exact .done (p.trans (List.suffix_append _ _)) line
  | step a p lt tail ih =>
    refine .step a (p.trans (List.suffix_append _ _)) lt ?_
    cases a with
    | zero | one => simpa only [Key.record,List.append_assoc] using ih l
    | _ => exact tail

private theorem expand (a : Key) (win : (t.run [] ((Key.tile t.board a).act v)).succeeds) :
    (t.run [] v).succeeds := by
  rw [Key.tile,read_action] at win
  obtain ⟨n,hit⟩ := win
  refine prefix_bits a.pre v ⟨n+1,.step a (List.suffix_append _ _) (Nat.lt_succ_self n) ?_⟩
  simpa only [List.append_nil] using extend hit (a.record ([]++a.pre))

private theorem physical_cons {b : Board} (a : Key)
    (win : ProjectivelyReachable (b.matrices.map IntMatrix2.cast) ((Key.tile b a).act v) z) :
    ProjectivelyReachable (b.matrices.map IntMatrix2.cast) v z := by
  obtain ⟨xs,ok,line⟩ := win
  have mem : (Key.tile b a).mat.cast ∈ b.matrices.map IntMatrix2.cast :=
    List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_,a.mem,rfl⟩,rfl⟩
  exact ⟨_::xs,wordOver_cons mem ok,by rw [matrixWordProduct_cons, Matrix2.apply_mul]; exact line⟩

private theorem physical_bits {b : Board} (l : List Bool)
    (win : ProjectivelyReachable (b.matrices.map IntMatrix2.cast) (readBits l v) z) :
    ProjectivelyReachable (b.matrices.map IntMatrix2.cast) v z := by
  induction l generalizing v with
  | nil => exact win
  | cons d l ih =>
    refine physical_cons (Key.bit d) ?_
    rw [Key.tile,read_action,Key.bit_pre,readBits,Key.bit_act]
    exact ih win

private theorem assemble (run : Hit t n h w) (endAt : SameLine (readBits Key.stop z) t.target)
    (eq : SameLine (readBits h v) w) :
    ProjectivelyReachable (t.board.matrices.map IntMatrix2.cast) v z := by
  induction run generalizing v with
  | done p line =>
    obtain ⟨l,rfl⟩ := p
    rw [read_append] at eq
    have endLine := read_cancel Key.stop (eq.trans (line.trans endAt.symm))
    exact physical_bits l ⟨[],wordOver_nil _,by rw [matrixWordProduct_nil, Matrix2.apply_identity]; exact endLine⟩
  | @step m n h w a p _ _ ih =>
    have moved := (a.fire t.board).congruent eq
    by_cases plain : ∃ d, a=Key.bit d
    · obtain ⟨d,rfl⟩ := plain
      refine ih ?_
      rw [Key.bit_record,read_append,readBits,readBits]
      rwa [Key.bit_act] at moved
    have reset : a.record h=[] := by
      cases a with
      | zero => exact False.elim (plain ⟨false,rfl⟩)
      | one => exact False.elim (plain ⟨true,rfl⟩)
      | _ => rfl
    obtain ⟨l,rfl⟩ := p
    refine physical_bits l (physical_cons a (ih ?_))
    rw [reset,readBits,Key.tile,read_action]
    rwa [read_append] at moved

theorem unrestricted (endAt : SameLine (readBits Key.stop z) t.target) :
    ProjectivelyReachable (t.board.matrices.map IntMatrix2.cast) v z ↔ (t.run [] v).succeeds := by
  constructor
  · rintro ⟨w,ok,line⟩
    obtain ⟨xs,over,rfl⟩ := lift_word (letters := Key.all)
      (f := fun a => (Key.tile t.board a).mat) ok
    clear ok over
    induction xs generalizing v with
    | nil =>
      rw [List.map_nil,matrixWordProduct_nil,Matrix2.apply_identity] at line
      exact prefix_bits Key.stop v ⟨0,.done (List.suffix_append _ _)
        ((read_same _ line).trans endAt)⟩
    | cons a xs ih =>
      rw [List.map_cons,matrixWordProduct_cons,Matrix2.apply_mul] at line
      exact expand a (ih line)
  · rintro ⟨n,run⟩
    exact assemble run endAt (.refl v)

end Test
end Planar.Sieve
