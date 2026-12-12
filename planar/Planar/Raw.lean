import Planar.Wins

/-! # Expanding a clock tick into authorized individual letters -/

namespace Planar.Shuttle
open Mortality Paths OneCounter

/-- Raw exponents of two and three, with the control residue. -/
structure Register where
  /-- Control. -/
  z : Nat
  /-- Exponent of two. -/
  a : Nat
  /-- Exponent of three. -/
  b : Nat

/-- The test accompanying a residue succeeds on the data. -/
def Live (z a b : Nat) := ∃ g, Lit z g ∧ g.Takes a b

/-- One fraction, including the test on entry. -/
def Raw (x y : Register) :=
  ∃ r : Ratio, y.z=r.go x.z ∧ r.Move x.a x.b y.a y.b ∧ Live y.z y.a y.b

/-- Starting exponent of two. -/
def initialPower (n : Nat) := unit*(period*(14*2^n))

/-- Initial register. -/
def beginAt (n : Nat) : Register := ⟨start,initialPower n,0⟩

theorem ready (n : Nat) : Live start (initialPower n) 0 :=
  ⟨.free,.center start_phase (by rw [start_board]; exact Board.firstSite),trivial⟩

variable {a b c d z : Nat} {u v : List Ratio}

private theorem split_trip (trip : Trip (u++v) a b c d) :
    ∃ i j, Trip u a b i j ∧ Trip v i j c d := by
  induction u generalizing a b with
  | nil => exact ⟨a,b,.nil,trip⟩
  | cons r u ih =>
    cases trip with
    | cons step later =>
      obtain ⟨i,j,first,second⟩ := ih later
      exact ⟨i,j,.cons step first,second⟩

private theorem cross (trip : Trip u a b c d) (ok : clear (z%pitch) u=true)
    (plain : Paths.inner (z%pitch) u=true) (endAt : Live (Paths.apply z u) c d) :
    Reaches Raw ⟨z,a,b⟩ ⟨Paths.apply z u,c,d⟩ := by
  induction trip generalizing z with
  | nil => exact .refl _
  | @cons a b c d i j w r step later ih =>
    rw [clear,Bool.and_eq_true,← Ratio.local_phase] at ok
    rw [Paths.inner,Bool.and_eq_true,← Ratio.local_phase] at plain
    have first : Live (r.go z) i j := by
      rcases Bool.or_eq_true_iff.mp plain.1 with empty|lit
      · obtain rfl := List.isEmpty_iff.mp empty
        cases later
        exact endAt
      · exact ⟨.free,⟨ok.1,.inr (.inl ⟨lit,rfl⟩)⟩,trivial⟩
    exact (Reaches.single (show Raw ⟨z,a,b⟩ ⟨r.go z,i,j⟩ from
      ⟨r,rfl,step,first⟩)).trans (ih ok.2 plain.2 endAt)

private theorem push {x y : Point} (time : Tick x y) (low : z<stepSize)
    (phaseAt : z%pitch=hub) (same : dials z=x.board) :
    ∃ t, t<stepSize ∧ t%pitch=hub ∧ dials t=y.board ∧
      Reaches Raw ⟨z,unit*x.a,unit*x.b⟩ ⟨t,unit*y.a,unit*y.b⟩ := by
  obtain ⟨s,p,g,yes,next,move,site,test⟩ := time
  have eq : dials (Paths.apply z (word s p))=y.board := by rw [ticks,same,next]
  have last : Paths.apply z (word s p)%pitch=hub := by rw [phase,phaseAt,through]
  have lit : Lit (Paths.apply z (word s p)) g := .center last (by rw [eq]; exact site)
  refine ⟨_,Paths.small low,last,eq,?_⟩
  obtain ⟨a,b,first,second⟩ := split_trip (u := stem s p) (v := rest s p) (fund p move)
  obtain ⟨h,i,j,k,_⟩ := body s p
  have notchAt : Paths.apply z (stem s p)%pitch=notch s p := by rw [phase,phaseAt]; rfl
  rw [word,apply_append] at lit ⊢
  exact (cross first (by rw [phaseAt]; exact h) (by rw [phaseAt]; exact i)
    ⟨.free,.arm low phaseAt (by rw [same]; exact yes),trivial⟩).trans
      (cross second (by rw [notchAt]; exact j) (by rw [notchAt]; exact k)
        ⟨g,lit,Check.lift test⟩)

private theorem unfold_path {n : Nat} {x : Point} (run : Reaches Tick (root n) x) :
    ∃ t, t<stepSize ∧ t%pitch=hub ∧ dials t=x.board ∧
      Reaches Raw (beginAt n) ⟨t,unit*x.a,unit*x.b⟩ := by
  induction run with
  | refl => exact ⟨_,start_lt,start_phase,start_board,.refl _⟩
  | tail _ step ih =>
    obtain ⟨_,low,eq,mark,path⟩ := ih
    obtain ⟨t,lt,homeAt,same,more⟩ := push step low eq mark
    exact ⟨_,lt,homeAt,same,path.trans more⟩

theorem send {n : Nat} (halt : SourceMachine.U2Halts n) :
    ∃ i j, Reaches Raw (beginAt n) ⟨stop,i,j⟩ := by
  obtain ⟨_,_,run⟩ := drive halt
  obtain ⟨_,low,eq,mark,path⟩ := unfold_path run
  obtain rfl := stop_unique low eq mark
  exact ⟨_,_,path⟩

end Planar.Shuttle
