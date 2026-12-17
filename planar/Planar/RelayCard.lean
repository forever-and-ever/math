import Planar.RelayUnite

/-!
# The memory of a physical record

Each vertex sees a bounded number of frames on either side. The
stored end mark makes the instant at which recording stops visible.
The key operation is to glue along a vertex, including its two
overlapping windows.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge HeptagonalRelay

namespace Plan

/-- Number of frames visible in each direction. -/
def horizon := 300*spanBeat

/-- Lead time of the last frame that can begin a train. -/
def lead := 672*spanBeat/100

/-- Visible labels, indexed by distance. A missing left label means
that the requested frame would precede the beginning of the plan. -/
abbrev Card (g : Scale) (target : ℕ) :=
  Fin (horizon+1) → Label g target × Option (Label g target)

/-- A finite record at frame i. -/
def card {g : Scale} {target : ℕ} (a : Plan g target) (i : ℕ) : Card g target :=
  fun k => (a.label (i+k.val),if k.val ≤ i then some (a.label (i-k.val)) else none)

variable {g : Scale} {target i j k l : ℕ} {a b c : Plan g target}

theorem lead_bounds : spanBeat < lead ∧ lead < horizon := by decide

theorem center (eq : a.card i = b.card j) : a.label i = b.label j :=
  congrArg Prod.fst (congrFun eq ⟨0,Nat.zero_lt_succ _⟩)

theorem forward (eq : a.card i = b.card j) (lo : i ≤ k) (hi : k ≤ i+horizon)
    (align : k+j=l+i) : a.label k = b.label l := by
  let d : Fin (horizon+1) := ⟨k-i,by omega⟩
  have same : a.label (i+(k-i)) = b.label (j+(k-i)) :=
    congrArg Prod.fst (congrFun eq d)
  rwa [show i+(k-i) = k by omega,show j+(k-i) = l by omega] at same

theorem backward (eq : a.card i = b.card j) (hi : k ≤ i) (lo : i ≤ k+horizon)
    (align : k+j=l+i) : a.label k = b.label l := by
  let d : Fin (horizon+1) := ⟨i-k,by omega⟩
  have same := congrArg Prod.snd (congrFun eq d)
  simp only [card,d,if_pos (show i-k ≤ i by omega),if_pos (show i-k ≤ j by omega),
    Option.some.injEq] at same
  rwa [show i-(i-k)=k by omega,show j-(i-k)=l by omega] at same

theorem scan (eq : a.card i = b.card j) (lo : i ≤ k+horizon) (hi : k ≤ i+horizon)
    (align : k+j=l+i) : a.label k = b.label l :=
  (le_total i k).elim (fun up => forward eq up hi align) (fun down => backward eq down lo align)

theorem beginning (eq : a.card i = b.card j) : i = 0 ↔ j = 0 := by
  have same := date_eq.mp (label_eq.mp (center eq)).2.1
  unfold cap at same
  omega

theorem endMark (eq : a.card i = b.card j) {d : ℕ} (range : d ≤ horizon) :
    i+d = a.extent ↔ j+d = b.extent := by
  have same := forward eq (k := i+d) (l := j+d) (by omega) (by omega) (by omega)
  exact (label_eq.mp same).2.2.2.2.2

theorem Joined.past (h : Joined a i b j c) (eq : a.card i = b.card j) (k : ℕ) (lo : k ≤ i) :
    c.card k = a.card k := by
  funext d
  have reach := d.isLt
  have front : c.label (k+d.val) = a.label (k+d.val) := by
    rcases le_total (k+d.val) i with old | tail
    · exact h.earlier _ old
    · let t := k+d.val+j-i
      have cross : k+d.val+j = t+i := by unfold t; omega
      exact (h.later _ _ tail cross).trans (forward eq tail (by omega) cross).symm
  have back := h.earlier (k-d.val) (by omega)
  simp only [card,front,back]

theorem Joined.future (h : Joined a i b j c) (eq : a.card i = b.card j)
    (lo : i ≤ k) (align : k+j=l+i) : c.card k = b.card l := by
  funext d
  have reach := d.isLt
  have clip := date_eq.mp (label_eq.mp (center eq)).2.1
  have long : horizon ≤ cap target := Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)
  have front := h.later (k+d.val) (l+d.val) (by omega) (by omega)
  have ok : d.val ≤ k ↔ d.val ≤ l := by omega
  simp only [card,front,ok]
  by_cases live : d.val ≤ l
  · have cross : k-d.val+j = l-d.val+i := by omega
    have same : c.label (k-d.val) = b.label (l-d.val) := by
      rcases le_total i (k-d.val) with tail | old
      · exact h.later _ _ tail cross
      · exact (h.earlier _ old).trans (backward eq old (by omega) cross)
    rw [same]
  · rw [if_neg live,if_neg live]

end Plan

end Planar.Relay
