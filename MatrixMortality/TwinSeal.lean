import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two forced endings at denominator ten

Read from the output. A cut takes the excess to one and leaves
an input integral at three. Below ten the cut has at most four
translations. Iterating this finite test on a whole interval
with a free trit tail isolates two words with the same action.
-/

namespace MatrixMortality.TwinSeal

/-- The two generators. -/
inductive Letter
  | A
  | B
  deriving DecidableEq

open Letter

/-- The contracting slope. -/
def a : ℚ := 3/10

/-- Word action in matrix order, first listed letter acting last. -/
def run : List Letter → ℚ → ℚ
  | [], x => x
  | A :: w, x => a * run w x
  | B :: w, x => 1 + 20/3 * run w x

/-- The reduced denominator is prime to three. -/
abbrev Clean (x : ℚ) : Prop := Nat.Coprime 3 x.den

variable {w p q : List Letter} {x y : ℚ}

private theorem plus (hx : Clean x) (hy : Clean y) : Clean (x+y) :=
  (hx.mul_right hy).of_dvd_right (Rat.add_den_dvd x y)

private theorem minus (hx : Clean x) (hy : Clean y) : Clean (x-y) :=
  (hx.mul_right hy).of_dvd_right (Rat.sub_den_dvd x y)

private theorem times (hx : Clean x) (hy : Clean y) : Clean (x*y) :=
  (hx.mul_right hy).of_dvd_right (Rat.mul_den_dvd x y)

private theorem power {b : ℚ} (hb : Clean b) (n : ℕ) : Clean (b^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    decide
  | succ n ih =>
    rw [pow_succ]
    exact times ih hb

private theorem cleanA : Clean a := by decide +kernel

private theorem cleanTwo : Clean (2 : ℚ) := by decide

private theorem ap : 0 < a := by norm_num [a]

private theorem comp (p q : List Letter) (x : ℚ) : run (p++q) x = run p (run q x) := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp only [List.cons_append, run, ih]

private theorem live (w : List Letter) (hx : 0 ≤ x) : 0 ≤ run w x := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    cases i with
    | A => exact mul_nonneg ap.le ih
    | B => exact add_nonneg zero_le_one (mul_nonneg (by norm_num) ih)

private def bcount : List Letter → ℕ
  | [] => 0
  | A :: t => bcount t
  | B :: t => bcount t + 1

private def ht : List Letter → ℤ
  | [] => 0
  | A :: t => ht t + 1
  | B :: t => ht t - 1

private theorem length (w : List Letter) : (w.length : ℤ) = ht w + 2 * bcount w := by
  induction w with
  | nil => simp [ht, bcount]
  | cons i w ih => cases i <;> simp only [ht, bcount, List.length_cons] <;> omega

private theorem action (w : List Letter) (x : ℚ) :
    run w x = run w 0 + 2^bcount w * a^ht w * x := by
  induction w with
  | nil => simp [run, bcount, ht]
  | cons i w ih =>
    cases i with
    | A =>
      rw [run, ih, run, ht, bcount, zpow_add₀ ap.ne', zpow_one]
      ring
    | B =>
      rw [run, ih, run, ht, bcount, zpow_sub₀ ap.ne', zpow_one, pow_succ]
      unfold a
      ring

private theorem positive (w : List Letter) (hx : 0 < x) : 0 < run w x := by
  rw [action]
  have slope : 0 < a^ht w := zpow_pos ap _
  exact add_pos_of_nonneg_of_pos (live w le_rfl) (by positivity)

private theorem large (high : 2 ≤ (2:ℚ)^bcount w) (level : ht w ≤ 0)
    (pos : 0 ≤ x) : 2*x ≤ run w x := by
  have slope : 1 ≤ a^ht w := by
    simpa using zpow_right_anti₀ ap (by norm_num [a] : a ≤ 1) level
  have gain : 2 ≤ (2:ℚ)^bcount w * a^ht w :=
    high.trans (le_mul_of_one_le_right (by positivity) slope)
  rw [action]
  exact (mul_le_mul_of_nonneg_right gain pos).trans (le_add_of_nonneg_left (live w le_rfl))

private theorem climbs (nonempty : w ≠ []) (start : 48/5 ≤ x) (finish : run w x < 10) :
    1 ≤ ht w := by
  by_contra! low
  have size := length w
  have count : 1 ≤ bcount w := by
    have ne : 0 < w.length := List.length_pos_iff.mpr nonempty
    omega
  have high : 2 ≤ (2:ℚ)^bcount w := by
    simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) count
  have bill := large high (by omega) (show 0 ≤ x by linarith only [start])
  linarith only [bill, finish, start]

-- Reading the remaining word backwards from height h, require every B
-- to start at nonnegative height. The final height is tested separately.
private def Safe : ℤ → List Letter → Prop
  | _, [] => True
  | h, A :: t => Safe (h+1) t
  | h, B :: t => 0 ≤ h ∧ Safe (h-1) t

private theorem kept (hx : Clean x) (w : List Letter) (h : ℤ) (safe : Safe h w)
    (endLevel : 0 ≤ h + ht w) : Clean (a^h * run w x) := by
  have whole (i : ℤ) (hi : 0 ≤ i) : Clean (a^i) := by
    simpa [Int.toNat_of_nonneg hi] using
      (show Clean (a^(i.toNat : ℤ)) by rw [zpow_natCast]; exact power cleanA i.toNat)
  induction w generalizing h with
  | nil =>
    exact times (whole h (by simpa [ht] using endLevel)) hx
  | cons i w ih =>
    cases i with
    | A =>
      have step : 0 ≤ h+1+ht w := by
        rw [show h+1+ht w = h+ht (A::w) by rw [ht]; omega]
        exact endLevel
      simpa only [run, zpow_add₀ ap.ne', zpow_one, mul_assoc] using ih (h+1) safe step
    | B =>
      have step : 0 ≤ h-1+ht w := by
        rw [show h-1+ht w = h+ht (B::w) by rw [ht]; omega]
        exact endLevel
      have lower := plus (whole h safe.1) (times cleanTwo (ih (h-1) safe.2 step))
      rw [show a^h * run (B::w) x = a^h + 2 * (a^(h-1) * run w x) by
        rw [run, zpow_sub₀ ap.ne', zpow_one]
        unfold a
        ring]
      exact lower

private theorem skip (w : List Letter) (n : ℕ) (safe : Safe (-(n : ℤ)) w)
    (goal : (n : ℤ) ≤ ht w) :
    ∃ q, w = List.replicate n A ++ q ∧ Safe 0 q ∧ ht w = ht q + n := by
  induction n generalizing w with
  | zero => exact ⟨w, by simp, by simpa using safe, by simp⟩
  | succ n ih =>
    cases w with
    | nil => exact False.elim (by have : (↑(n+1) : ℤ) ≤ 0 := goal; omega)
    | cons i w =>
      cases i with
      | B =>
        have bad : 0 ≤ -(↑(n+1) : ℤ) := safe.1
        omega
      | A =>
        have step : Safe (-(n : ℤ)) w := by
          rw [show -(n : ℤ) = -(↑(n+1) : ℤ) + 1 by omega]
          exact safe
        have high : (↑(n+1) : ℤ) ≤ ht w + 1 := goal
        obtain ⟨q, eq, ok, level⟩ := ih w step (by omega)
        exact ⟨q, by rw [List.replicate_succ, List.cons_append, eq], ok, by rw [ht]; omega⟩

-- The last B starting at nonpositive height must be followed by
-- enough A's to get back to height one before any further B.
private theorem deep (w : List Letter) (h : ℤ) (endLevel : 1 ≤ h + ht w)
    (bad : ¬ Safe (h-1) w) :
    ∃ p q n, w = p ++ B :: (List.replicate n A ++ q) ∧
      h + ht p ≤ 0 ∧ 2 ≤ n ∧ Safe 0 q ∧ 0 ≤ ht q ∧ h + ht p + n = 2 := by
  induction w generalizing h with
  | nil => exact (bad trivial).elim
  | cons i w ih =>
    cases i with
    | A =>
      have high : 1 ≤ h + (ht w + 1) := endLevel
      have next : ¬ Safe (h+1-1) w := by
        rw [show h+1-1 = h-1+1 by omega]
        exact bad
      obtain ⟨p,q,n,eq,cost,s,tail,lo,level⟩ := ih (h+1) (by omega) next
      exact ⟨A::p,q,n, by rw [List.cons_append, eq], by rw [ht]; omega, s, tail, lo,
        by rw [ht]; omega⟩
    | B =>
      have high : 1 ≤ h + (ht w - 1) := endLevel
      by_cases ok : Safe (h-1-1) w
      · have low : h ≤ 0 := by
          by_contra! pos
          exact bad ⟨by omega, ok⟩
        let n := (2-h).toNat
        have count : (n : ℤ) = 2-h := by omega
        have tail : Safe (-(n : ℤ)) w := by
          rw [show -(n : ℤ) = h-1-1 by omega]
          exact ok
        obtain ⟨q,eq,last,level⟩ := skip w n tail (by omega)
        exact ⟨[],q,n, by rw [List.nil_append,eq], by rw [ht]; omega, by omega, last,
          by omega, by rw [ht]; omega⟩
      · obtain ⟨p,q,n,eq,cost,s,tail,lo,level⟩ := ih (h-1) (by omega) ok
        exact ⟨B::p,q,n, by rw [List.cons_append,eq], by rw [ht]; omega, s, tail, lo,
          by rw [ht]; omega⟩

-- All nontrivial cuts end (in this order) with at least two A's.
private def stems : ℕ → List (List Letter)
  | 0 => [[A,A]]
  | n+1 => [A,A] :: (stems n).flatMap fun r => [A::r,B::r]

private theorem stem {n : ℕ} (p : List Letter) (size : p.length ≤ n) :
    p ++ [A,A] ∈ stems n := by
  induction n generalizing p with
  | zero =>
    have empty : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [empty, stems]
  | succ n ih =>
    cases p with
    | nil => simp [stems]
    | cons i p =>
      have far := ih p (by simpa using size)
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, far, ?_⟩)
      cases i <;> simp

private theorem short (head : 1 ≤ ht w) (hx : Clean x) (xp : 0 ≤ x)
    (cap : run w x < 10) :
    ∃ p ∈ [A] :: stems 7, ∃ q, w = p ++ q ∧ ht p = 1 ∧ Clean (run q x) := by
  by_cases clean : Safe (-1) w
  · cases w with
    | nil => exact (by decide : ¬ (1 : ℤ) ≤ 0) head |>.elim
    | cons i w =>
      cases i with
      | B => exact (by decide : ¬ (0 : ℤ) ≤ -1) clean.1 |>.elim
      | A =>
        have level : 1 ≤ ht w + 1 := head
        have safe : Safe 0 w := clean
        exact ⟨[A], by simp, w, rfl, rfl, by simpa using kept hx w 0 safe (by omega)⟩
  obtain ⟨p,q,n,eq,cost,steps,tail,lo,level⟩ := deep w 0 (by simpa using head) clean
  let c := p ++ B :: List.replicate n A
  have calcHt (p : List Letter) : ht (p ++ B :: List.replicate n A) = ht p + n - 1 := by
    have lift (k : ℕ) : ht (List.replicate k A) = k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ht, ih]
    induction p with
    | nil => simp [ht, lift]
    | cons i p ih => cases i <;> simp only [List.cons_append, ht, ih] <;> omega
  have calcB (p : List Letter) : bcount (p ++ B :: List.replicate n A) = bcount p + 1 := by
    have lift (k : ℕ) : bcount (List.replicate k A) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, bcount, ih]
    induction p with
    | nil => simp [bcount, lift]
    | cons i p ih => cases i <;> simp [bcount, ih]
  have cheap : 2^bcount p < (10 : ℚ) := by
    have rise : 1 ≤ a^ht p := by
      have neg : ht p ≤ 0 := by omega
      simpa using zpow_right_anti₀ ap (by norm_num [a] : a ≤ 1) neg
    let t := B :: (List.replicate n A ++ q)
    have one : 1 ≤ run t x :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) (live _ xp))
    calc
      (2:ℚ)^bcount p ≤ 2^bcount p * a^ht p * run t x :=
        (le_mul_of_one_le_right (by positivity) rise).trans
          (le_mul_of_one_le_right (by have := ap; positivity) one)
      _ ≤ run p (run t x) := by
        rw [action p]
        exact le_add_of_nonneg_left (live p le_rfl)
      _ = run w x := by rw [eq, comp]
      _ < 10 := cap
  have few : bcount p ≤ 3 := by
    by_contra! many
    have bill := pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num)
      (show 4 ≤ bcount p by omega)
    linarith only [bill, cheap]
  have height : ht c = 1 := by
    rw [show c = p ++ B :: List.replicate n A from rfl, calcHt]
    omega
  have extra : bcount c = bcount p + 1 := calcB p
  have size : c.length ≤ 9 := by have := length c; omega
  have ends : ∃ r, c = r ++ [A,A] := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le steps
    refine ⟨p ++ B :: List.replicate k A, ?_⟩
    simp only [c, hk, List.append_assoc, List.cons_append, Nat.add_comm 2 k, List.replicate_add]
    rfl
  obtain ⟨r,hr⟩ := ends
  have small : r.length ≤ 7 := by
    have total : r.length + 2 = c.length := by simp [hr]
    omega
  have allowed : c ∈ stems 7 := by rw [hr]; exact stem r small
  exact ⟨c, List.mem_cons_of_mem _ allowed, q, by simp [c, eq], height,
    by simpa using kept hx q 0 tail (by omega)⟩

private def rate (p : List Letter) : ℚ := 2^bcount p * a

private def menu : List (List Letter) :=
  ([A] :: stems 7).filter fun p => decide (ht p = 1 ∧ run p 0 < 10 ∧ Clean (run p 0))

private theorem first (nonempty : w ≠ []) (hx : Clean x) (start : 48/5 ≤ x)
    (hy : Clean y) (cap : y < 10) (hit : run w x = y) :
    ∃ p ∈ menu, ∃ q, w = p ++ q ∧ Clean (run q x) ∧
      0 < rate p ∧ y = run p 0 + rate p * run q x := by
  have pos : 0 ≤ x := by linarith only [start]
  have bill := hit.trans_lt cap
  obtain ⟨p,incl,q,eq,level,last⟩ := short (climbs nonempty start bill) hx pos bill
  have map : y = run p 0 + rate p * run q x := by
    rw [← hit, eq, comp, action p, level, zpow_one, rate]
  have up : 0 < rate p := mul_pos (by positivity) ap
  have low : run p 0 < 10 := by
    linarith only [map, cap, mul_nonneg up.le (live q pos)]
  have whole : Clean (rate p) := times (power cleanTwo _) cleanA
  have integral : Clean (run p 0) := by
    rw [show run p 0 = y - rate p * run q x by rw [map]; ring]
    exact minus hy (times whole last)
  exact ⟨p,List.mem_filter.mpr ⟨incl,decide_eq_true ⟨level,low,integral⟩⟩,q,eq,last,up,map⟩

/-- A pair of endings, in matrix order. -/
def twins : List (List Letter) :=
  [[A,B,B,A,A,A,B,B,A,A,B,A,A,A,B,B,A,A,B,A,A,A,B,A,A,A,A,B,A,A],
   [B,A,A,B,B,A,A,A,A,B,B,A,A,A,A,A,B,A,B,B,B,A,A,A,A,A,A,B,A,A]]

/-- The two endings implement this same map. -/
def stamp (t : ℚ) : ℚ := 37971491/3906250 + 59049/9765625 * t

private structure Line where
  base : ℚ
  gain : ℚ
  deriving DecidableEq

private def undo (p : List Letter) (f : Line) : Line :=
  ⟨(f.base - run p 0) / rate p, f.gain / rate p⟩

private def roof (bound : ℚ) (f : Line) : ℚ := f.base + bound * f.gain

private def blocked (bound : ℚ) (f : Line) : Bool :=
  decide (roof bound f ≤ 0 ∨ (Clean f.gain ∧ ¬ Clean f.base))

-- The value none flags a branch that still needs proof. Empty lists
-- mean that the input or trit test has ruled out every continuation.
private def sweep (bound : ℚ) : ℕ → Line → List (Option (List Letter))
  | 0, f => [if f = ⟨0,1⟩ then some [] else none]
  | n+1, f => menu.flatMap fun p =>
    let g := undo p f
    if blocked bound g then []
    else if 0 < n → roof bound g < 48/5 then (sweep bound n g).map (Option.map (p ++ ·))
    else [none]

private def root : Line := ⟨37971491/3906250,59049/9765625⟩

private theorem check : sweep 3 10 root = twins.map some := by decide +kernel

variable {t : ℚ}

private theorem sound (bound : ℚ) (n : ℕ) (f : Line) (hx : Clean x) (start : 48/5 ≤ x)
    (htail : Clean t) (small : t ≤ bound) (word : List Letter) (nonempty : 0 < n → word ≠ [])
    (clean : Clean (run word x)) (cap : 0 < n → run word x < 10)
    (up : 0 < f.gain) (hit : run word x = f.base + f.gain * t) :
    ∃ out ∈ sweep bound n f, ∀ p, out = some p → ∃ q, word = p ++ q ∧ run q x = t := by
  induction n generalizing f word with
  | zero =>
    by_cases finish : f = ⟨0,1⟩
    · subst f
      refine ⟨some [], by simp [sweep], ?_⟩
      intro p hp
      obtain rfl : [] = p := Option.some.inj hp
      exact ⟨word,rfl, by simpa using hit⟩
    · exact ⟨none, by simp [sweep,finish], by simp⟩
  | succ n ih =>
    obtain ⟨p,allowed,q,eq,whole,scale,link⟩ :=
      first (nonempty (by omega)) hx start clean (cap (by omega)) rfl
    let g := undo p f
    have rising : 0 < g.gain := div_pos up scale
    have here : run q x = g.base + g.gain*t := by
      change run q x = (f.base-run p 0)/rate p + f.gain/rate p*t
      field_simp
      linear_combination hit - link
    have limit : run q x ≤ roof bound g := by
      rw [here, roof, mul_comm bound]
      exact add_le_add_right (mul_le_mul_of_nonneg_left small rising.le) _
    have liveQ := positive q (show 0 < x by linarith only [start])
    have pass : blocked bound g = false := by
      have integral (unit : Clean g.gain) : Clean g.base := by
        rw [show g.base = run q x - g.gain*t by rw [here]; ring]
        exact minus whole (times unit htail)
      have cost := liveQ.trans_le limit
      simp [blocked, cost.not_ge]
      exact integral
    have enter (out : Option (List Letter))
        (entry : out ∈ if 0 < n → roof bound g < 48/5
          then (sweep bound n g).map (Option.map (p ++ ·))
          else [none]) : out ∈ sweep bound (n+1) f := by
      rw [sweep]
      refine List.mem_flatMap.mpr ⟨p, allowed, ?_⟩
      simpa only [show undo p f = g from rfl, pass, Bool.false_eq_true, ↓reduceIte] using entry
    by_cases lower : 0 < n → roof bound g < 48/5
    · have under (hn : 0 < n) := lt_of_le_of_lt limit (lower hn)
      have ne (hn : 0 < n) : q ≠ [] := by
        rintro rfl
        exact (under hn).not_ge start
      have size (hn : 0 < n) : run q x < 10 := by linarith only [under hn]
      obtain ⟨o, inside, data⟩ := ih g q ne whole size rising here
      refine ⟨o.map (p ++ ·), enter _ ?_, ?_⟩
      · rw [if_pos lower]
        exact List.mem_map_of_mem inside
      intro r hr
      cases o with
      | none => cases hr
      | some s =>
        obtain rfl : p ++ s = r := Option.some.inj hr
        obtain ⟨v,hv,goal⟩ := data s rfl
        exact ⟨v, by rw [eq,hv,List.append_assoc],goal⟩
    · exact ⟨none, enter _ (by simp [lower]), by simp⟩

/-- The two words really are distinct and have the claimed counts. -/
theorem count : twins.length = 2 ∧ twins.Nodup ∧
    ∀ p ∈ twins, p.length = 30 ∧ p.count A = 20 ∧ p.count B = 10 := by
  decide +kernel

/-- Both endings send every input to the same output. -/
theorem value (hp : p ∈ twins) (x : ℚ) : run p x = stamp x := by
  have table : ∀ w ∈ twins, run w 0 = root.base ∧ run w 1 = root.base + root.gain := by
    decide +kernel
  obtain ⟨zero,one⟩ := table p hp
  have slope : 2^bcount p * a^ht p = root.gain := by
    have identity := action p 1
    linarith only [identity,zero,one]
  rw [action,zero,slope]
  rfl

/-- All nonempty hits from a clean input at least 48/5 to a stamped
target peel one of the two endings, with no restriction on the word. -/
theorem force (hx : Clean x) (start : 48/5 ≤ x) (htail : Clean t)
    (small : t ≤ 3) (nonempty : w ≠ []) :
    run w x = stamp t ↔ ∃ p ∈ twins, ∃ q, w = p ++ q ∧ run q x = t := by
  constructor
  · intro hit
    have up : 0 < root.gain := by decide +kernel
    have form : run w x = root.base + root.gain * t := hit
    have clean : Clean (run w x) := by
      rw [form]
      exact plus (by decide +kernel) (times (by decide +kernel) htail)
    have cap : run w x < 10 := by
      have high : root.base + root.gain*3 < 10 := by decide +kernel
      rw [form]
      exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left small up.le) _) high
    obtain ⟨o,member,data⟩ := sound 3 10 root hx start htail small w
      (fun _ => nonempty) clean (fun _ => cap) up form
    have inside : o ∈ twins.map some := check ▸ member
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp inside
    exact ⟨p,hp,data p rfl⟩
  · rintro ⟨p,hp,q,rfl,target⟩
    rw [comp,value hp,target]

private theorem low {n : ℕ} (late : 0 < n) (cap : y ≤ 10) : a^n*y ≤ 3 := by
  have slope : a^n ≤ a := by
    simpa using pow_le_pow_of_le_one ap.le (by norm_num [a] : a ≤ 1) late
  have step := mul_le_mul_of_nonneg_left cap (pow_pos ap n).le
  calc
    a^n*y ≤ a^n*10 := step
    _ ≤ a*10 := mul_le_mul_of_nonneg_right slope (by norm_num)
    _ = 3 := by norm_num [a]

private theorem strip (hx : Clean x) (start : 48/5 ≤ x) (htail : Clean y) (n : ℕ)
    (cap : y ≤ 10) (word : List Letter) (hit : run word x = a^n*y) :
    ∃ q, word = List.replicate n A ++ q ∧ run q x = y := by
  induction n generalizing word with
  | zero => exact ⟨word, rfl, by simpa using hit⟩
  | succ n ih =>
    have small : a^(n+1)*y ≤ 3 := low (by omega) cap
    have ne : word ≠ [] := by
      rintro rfl
      have cost : x ≤ 3 := hit.le.trans small
      linarith only [start, cost]
    have tail := times (power cleanA n) htail
    have limit : a^(n+1)*y < 10 := by linarith only [small]
    obtain ⟨p,allowed,q,eq,last,scale,link⟩ :=
      first ne hx start (times (power cleanA _) htail) limit hit
    have xp : 0 < x := by linarith only [start]
    have qp := positive q xp
    have bill : run p 0 < 3 := by linarith only [mul_pos scale qp, link, small]
    have same : Clean (run p 0 / a) := by
      rw [show run p 0 / a = a^n*y - 2^bcount p * run q x by
        rw [div_eq_iff ap.ne']
        have sum : a^(n+1)*y = run p 0 + 2^bcount p*a*run q x := link
        linear_combination -sum]
      exact minus tail (times (power cleanTwo _) last)
    have table : ∀ p ∈ menu, run p 0 < 3 → Clean (run p 0 / a) → p = [A] := by
      decide +kernel
    obtain rfl := table p allowed bill same
    have factor : a*(a^n*y) = a*run q x := by
      rw [← mul_assoc, ← pow_succ', ← hit, eq, comp]
      rfl
    have next := (mul_left_cancel₀ ap.ne' factor).symm
    obtain ⟨r,hr,finish⟩ := ih q next
    exact ⟨r,by rw [eq,hr,List.replicate_succ]; rfl,finish⟩

private theorem runA (n : ℕ) (x : ℚ) : run (List.replicate n A) x = a^n*x := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [List.replicate_succ, run, ih, pow_succ', mul_assoc]

/-- A protected block consisting of n contractions and a choice of ending. -/
def block (n : ℕ) (x : ℚ) : ℚ := stamp (a^n*x)

/-- Every nonempty hit into the image peels an entire protected block. -/
theorem peel (hx : Clean x) (start : 48/5 ≤ x) (hy : Clean y)
    (cap : y ≤ 10) {n : ℕ} (pos : 0 < n) (ne : w ≠ []) :
    run w x = block n y ↔ ∃ p ∈ twins, ∃ q,
      w = p ++ List.replicate n A ++ q ∧ run q x = y := by
  constructor
  · intro hit
    obtain ⟨p,hp,r,eq,reach⟩ :=
      (force hx start (times (power cleanA n) hy) (low pos cap) ne).mp hit
    obtain ⟨q,hq,last⟩ := strip hx start hy n cap r reach
    exact ⟨p,hp,q,by rw [eq,hq,List.append_assoc],last⟩
  · rintro ⟨p,hp,q,rfl,goal⟩
    rw [comp,goal,comp,value hp,runA]
    rfl

/-- The rational fixed point of the protected block. -/
def fixed (n : ℕ) : ℚ := root.base/(1-root.gain*a^n)

private theorem fixed_eq (n : ℕ) : block n (fixed n) = fixed n := by
  have size : a^n ≤ 1 := pow_le_one₀ ap.le (by norm_num [a])
  have bound : root.gain*a^n < 1 :=
    (mul_le_of_le_one_right (by decide +kernel : 0 ≤ root.gain) size).trans_lt (by decide +kernel)
  have den := sub_pos.mpr bound
  change root.base + root.gain * (a^n * fixed n) = fixed n
  unfold fixed
  field_simp
  ring

private theorem fixed_clean (n : ℕ) : Clean (fixed n) := by
  let u := 9765625 * 10^n
  let v := 59049 * 3^n
  have step : (3:ℕ)^n ≤ 10^n := Nat.pow_le_pow_left (by decide) n
  have size : v < u := by
    have pos : 0 < (3:ℕ)^n := by positivity
    unfold v u
    omega
  have prime : Nat.Coprime 3 (u-v) := by
    have unit : Nat.Coprime 3 u :=
      Nat.Coprime.mul_right (by decide +kernel) (Nat.Coprime.pow_right n (by decide))
    refine Nat.prime_three.coprime_iff_not_dvd.mpr ?_
    intro bad
    have gap : 3 ∣ v := dvd_mul_of_dvd_left (by decide +kernel : 3 ∣ 59049) _
    have full : 3 ∣ u := by simpa [Nat.sub_add_cancel size.le] using dvd_add bad gap
    exact Nat.prime_three.coprime_iff_not_dvd.mp unit full
  have clean : Clean ((u : ℚ)/(↑(u-v) : ℚ)) := by
    have denom : (((u : ℚ)/(↑(u-v) : ℚ)).den : ℤ) ∣ (↑(u-v) : ℤ) := by
      simpa [Rat.divInt_eq_div] using Rat.den_dvd (u : ℤ) (↑(u-v) : ℤ)
    exact prime.of_dvd_right (Int.natCast_dvd_natCast.mp denom)
  have ratio : (1-root.gain*a^n) = (↑(u-v) : ℚ)/(u : ℚ) := by
    rw [Nat.cast_sub size.le]
    simp only [root,a,u,v,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow]
    field_simp
  rw [fixed,ratio,div_eq_mul_inv,inv_div]
  exact times (by decide +kernel) clean

/-- The fixed points themselves meet the hypotheses on both endpoints. -/
theorem bounds (n : ℕ) : Clean (fixed n) ∧ 48/5 ≤ fixed n ∧ fixed n ≤ 10 := by
  have gain : root.gain*a^n ≤ root.gain :=
    mul_le_of_le_one_right (by decide +kernel) (pow_le_one₀ ap.le (by norm_num [a]))
  have den := sub_pos.mpr (gain.trans_lt (by decide +kernel : root.gain < 1))
  refine ⟨fixed_clean n, (le_div_iff₀ den).mpr ?_, (div_le_iff₀ den).mpr ?_⟩
  · have floor : 48/5 ≤ root.base := by decide +kernel
    have extra := mul_nonneg (by decide +kernel : 0 ≤ root.gain) (pow_pos ap n).le
    linarith only [floor,extra]
  · have bill : root.base ≤ 10*(1-root.gain) := by decide +kernel
    linarith only [bill,gain]

/-- A concatenation of complete protected blocks, including no blocks. -/
inductive Spelling (n : ℕ) : List Letter → Prop where
  | empty : Spelling n []
  | more {p w : List Letter} (choice : p ∈ twins) (rest : Spelling n w) :
      Spelling n (p ++ List.replicate n A ++ w)

/-- At every positive delay the only clean source at least 48/5
which can hit the fixed point is that point itself. All hits are
exactly the free concatenations of the two complete blocks. -/
theorem isolate {n : ℕ} (pos : 0 < n) (hx : Clean x) (start : 48/5 ≤ x)
    (w : List Letter) :
    run w x = fixed n ↔ x = fixed n ∧ Spelling n w := by
  have loop := fixed_eq n
  have cap := (bounds n).2.2
  constructor
  · induction w using (measure (List.length (α := Letter))).wf.induction with
    | h w ih =>
      intro goal
      by_cases ne : w = []
      · subst w
        exact ⟨goal,.empty⟩
      have hit := goal.trans loop.symm
      obtain ⟨p,hp,q,eq,reach⟩ := (peel hx start (fixed_clean n) cap pos ne).mp hit
      have lt : q.length < w.length := by
        rw [eq,List.length_append,List.length_append,List.length_replicate]
        omega
      obtain ⟨same, rest⟩ := ih q lt reach
      exact ⟨same,eq.symm ▸ Spelling.more hp rest⟩
  · rintro ⟨rfl,code⟩
    induction code with
    | empty => rfl
    | more choice _ ih =>
      rw [comp,ih,comp,value choice,runA]
      exact loop

/-- Two distinct words with one more binary digit than cuts. -/
def tap : Bool → List Letter
  | false => [A,B,A,A,A,B,B,A,A,B,A,A,A,B,B,A,A,B,A,A,A,B,B,A,A,A]
  | true => [A,A,B,B,A,A,B,A,A,A,B,B,A,A,B,A,A,A,B,B,A,A,B,A,A,A]

private def bridge (i : Bool) : Line := ⟨if i then 29379/12500 else 499443/312500,13122/390625⟩

private theorem route (i : Bool) : sweep 10 8 (bridge i) = [some (tap i)] := by
  cases i <;> decide +kernel

private theorem tap_info (i : Bool) : (tap i).length = 26 ∧ (tap i).count A = 17 ∧
    (tap i).count B = 9 ∧ run (tap i) 0 = (bridge i).base ∧
    run (tap i) 1 = (bridge i).base + (bridge i).gain ∧
    Clean (bridge i).base ∧ Clean (bridge i).gain ∧
    0 < (bridge i).gain ∧ roof 10 (bridge i) ≤ 3 := by
  cases i <;> decide +kernel

private theorem connect (i : Bool) (t : ℚ) :
    run (tap i) t = (bridge i).base + (bridge i).gain*t := by
  obtain ⟨_,_,_,zero,one,_⟩ := tap_info i
  have slope : 2^bcount (tap i) * a^ht (tap i) = (bridge i).gain := by
    have identity := action (tap i) 1
    linarith only [identity,zero,one]
  rw [action,zero,slope]

/-- The choice of tap changes the intercept but not the slope or counts. -/
theorem charge (i : Bool) (t : ℚ) :
    (tap i).length = 26 ∧ (tap i).count A = 17 ∧ (tap i).count B = 9 ∧
    run (tap i) t = (if i then 29379/12500 else 499443/312500) + 2*(3/5)^8*t := by
  obtain ⟨n,u,v,_⟩ := tap_info i
  refine ⟨n,u,v,?_⟩
  rw [connect]
  norm_num [bridge]

/-- Either tap followed by a choice of ending is forced as a whole
on a nonempty hit. The inverse slope has valuation −1 at two. -/
theorem charged (hx : Clean x) (start : 48/5 ≤ x) (htail : Clean t)
    (cap : t ≤ 10) (i : Bool) (ne : w ≠ []) :
    run w x = stamp (run (tap i) t) ↔ ∃ p ∈ twins, ∃ q,
      w = p ++ tap i ++ q ∧ run q x = t := by
  obtain ⟨_,_,_,_,_,cleanBase,cleanGain,up,high⟩ := tap_info i
  have whole : Clean (run (tap i) t) := by
    rw [connect]
    exact plus cleanBase (times cleanGain htail)
  have low : run (tap i) t ≤ 3 := by
    rw [connect]
    have room : (bridge i).base + 10*(bridge i).gain ≤ 3 := high
    linarith only [room,mul_le_mul_of_nonneg_left cap up.le]
  constructor
  · intro hit
    obtain ⟨p,hp,r,eq,reach⟩ := (force hx start whole low ne).mp hit
    have live : r ≠ [] := by
      intro empty
      have size : run r x ≤ 3 := reach.le.trans low
      have large : 48/5 ≤ run r x := by rw [empty,run]; exact start
      linarith only [size,large]
    have size : run r x < 10 := (reach.le.trans low).trans_lt (by norm_num)
    have integral : Clean (run r x) := by rw [reach]; exact whole
    obtain ⟨o,member,data⟩ := sound 10 8 (bridge i) hx start htail cap r
      (fun _ => live) integral (fun _ => size) up (reach.trans (connect i t))
    have only : o = some (tap i) := List.mem_singleton.mp (route i ▸ member)
    obtain ⟨q,hq,goal⟩ := data _ only
    exact ⟨p,hp,q,by rw [eq,hq,List.append_assoc],goal⟩
  · rintro ⟨p,hp,q,rfl,goal⟩
    rw [comp,goal,comp,value hp]

end MatrixMortality.TwinSeal
