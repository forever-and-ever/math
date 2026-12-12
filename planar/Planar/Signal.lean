import Planar.Keys

/-!
# Separating the phase paths

A phase is allowed if it passes three bit filters. False positives
away from the six paths do not matter. Each wrong successor from a
path is checked against the filters in the kernel.
-/

namespace Planar.Shuttle.Paths

private def stamp (m : Nat) : Nat → List Ratio → Nat
  | x,[] => 1 <<< (x%m)
  | x,r::rs => (1 <<< (x%m)) ||| stamp m (r.hop x) rs

private def marks (m : Nat) (s : Side) :=
  stamp m hub (word s .still) ||| stamp m hub (word s .first) |||
  stamp m hub (word s .second)

private def sheet (m : Nat) := marks m .left ||| marks m .right

private def marked (m x : Nat) := (sheet m >>> (x%m))%2 == 1

/-- An outer approximation to the set of visited phases. -/
def painted (x : Nat) := marked 70001 x && marked 69001 x && marked 68001 x

/-- Exclude the surplus translation and halving even from the outer approximation. -/
def bright (x : Nat) :=
  painted x && !painted ((x+3)%pitch) && !painted ((2*x+(pitch-3))%pitch)

/-- Every visited phase after the start passes the filters. -/
def clear : Nat → List Ratio → Bool
  | _,[] => true
  | x,r::rs => bright (r.hop x) && clear (r.hop x) rs

/-- Strictly interior positions have no tests. -/
def inner : Nat → List Ratio → Bool
  | _,[] => true
  | x,r::rs => (rs.isEmpty || ordinary (r.hop x)) && inner (r.hop x) rs

/-- Every other successor fails a filter. -/
def forced : Nat → List Ratio → Bool
  | _,[] => true
  | x,r::rs => !bright (r.other.hop x) && forced (r.hop x) rs

/-- A conjunction over the six words, kept together to share the bit filters. -/
def every (f : Side → Pen → Bool) :=
  f .left .still && f .left .first && f .left .second &&
  f .right .still && f .right .first && f .right .second

theorem of_every {f} (pass : every f=true) (s p) : f s p=true := by
  simp only [every,Bool.and_eq_true] at pass
  cases s <;> cases p <;> tauto

/-- All possibilities for a four-letter stem. -/
def listed (w : List Ratio) : Bool :=
  w == stem .left .still || w == stem .left .first || w == stem .left .second ||
  w == stem .right .still || w == stem .right .first || w == stem .right .second

private def start (w : List Ratio) :=
  !clear hub w || if w.length=4 then listed w else pose hub w != hub

private def tree : Nat → List Ratio → Bool
  | 0,w => start w
  | n+1,w => (w.isEmpty || start w) && tree n (w++[.two]) && tree n (w++[.three])

/-- Both halves pass the tests. On the second half every continuation is forced. -/
def clean (s : Side) (p : Pen) : Bool :=
  clear hub (stem s p) && inner hub (stem s p) && notch s p != hub &&
  clear (notch s p) (rest s p) && inner (notch s p) (rest s p) &&
  forced (notch s p) (rest s p) && pose (notch s p) (rest s p) == hub

-- Each path has 840 letters. The joint calculation builds
-- the filters once and checks the stem tree and all six paths.
set_option maxRecDepth 64000 in
set_option maxHeartbeats 40000000 in
private theorem checked : (bright hub && tree 4 [] && every clean)=true := by decide +kernel

theorem home : bright hub=true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1

theorem clean_path (s p) : clean s p=true :=
  of_every (Bool.and_eq_true_iff.mp checked).2 s p

private theorem entrance {w : List Ratio} (low : 0<w.length) (le : w.length≤4) :
    start w=true := by
  have read {n : Nat} {l : List Ratio} (h : tree n l=true) (xs : List Ratio)
      (ne : 0<(l++xs).length) (len : xs.length≤n) : start (l++xs)=true := by
    induction xs generalizing n l with
    | nil =>
      simp only [List.append_nil] at ne ⊢
      cases n with
      | zero => exact h
      | succ =>
        simp only [tree,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff] at h
        exact h.1.1.resolve_left (fun eq => by rw [eq] at ne; contradiction)
    | cons r xs ih =>
      cases n with
      | zero => simp at len
      | succ n =>
        simp only [tree,Bool.and_eq_true] at h
        rw [show l++r::xs=(l++[r])++xs by simp] at ne ⊢
        exact ih (n := n) (by cases r; exact h.1.2; exact h.2) ne (by simpa using len)
  exact read (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2 w low le

theorem short {w} (low : 0<List.length w) (lt : w.length<4) (path : clear hub w=true) :
    pose hub w≠hub := by
  have ok := entrance low lt.le
  simpa [start,path,lt.ne] using ok

theorem identify {w} (len : List.length w=4) (path : clear hub w=true) :
    ∃ s p, w=stem s p := by
  have ok := entrance (show 0<w.length by omega) len.le
  simp [start,path,len,listed] at ok
  rcases ok with (((((a|a)|a)|a)|a)|a) <;> exact ⟨_,_,a⟩

end Planar.Shuttle.Paths
