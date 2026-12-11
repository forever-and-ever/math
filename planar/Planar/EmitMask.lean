import Planar.ReadMask

/-! Construct accepted filter words by synchronizing two periodic strings. -/

namespace Planar.Small
open Mortality Mortality.Compiler FixedAllocation Tape ROM Store
open Planar.Network (play point_nz)
set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

/-- Existence of an admissible word with the indicated projective action. -/
def Sends (s t : Vec2) := ∃ w : List Atom, (∀ x ∈ w, valid x) ∧ SameLine (play (expand w) s) t

theorem Sends.refl (s : Vec2) : Sends s s := ⟨[],by simp,SameLine.refl _⟩

theorem Sends.chain {s t u : Vec2} (a : Sends s t) (b : Sends t u) : Sends s u := by
  obtain ⟨xs,hx,px⟩ := a
  obtain ⟨ys,hy,py⟩ := b
  exact ⟨xs++ys,fun l hl => (List.mem_append.mp hl).elim (hx l) (hy l),by
    simpa [expand] using (physicalWordAction_append_sameLine codingPrime (expand xs) (expand ys) px py)⟩

theorem send {x : Atom} (ok : valid x) {s t : Vec2} (h : SameLine (play x.word s) t) : Sends s t :=
  ⟨[x],by simpa using ok,by simpa [expand] using h⟩

/-- Select the test or synchronization phase of a filter. -/
def phaseOf (r : R) (sync : Bool) := if sync then (gate r).sync else (gate r).test

private theorem scanZeros (r : R) (slow : r ∈ slowRules) (sync : Bool) {i : Nat} (hi : i<r.mask.span) (z n : Nat) :
    Sends (smear (phaseOf r sync) (r.mask.rom i) z n)
      (smear (phaseOf r sync) (r.mask.rom ((i+z)%r.mask.span)) 0 n) := by
  induction z generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt hi] using Sends.refl (smear (phaseOf r sync) (r.mask.rom i) 0 n)
  | succ z ih =>
    have eq : (r.mask.next i + z)%r.mask.span=(i+(z+1))%r.mask.span := by
      rw [Mask.next,Nat.mod_add_mod];congr 1;omega
    have next := eq ▸ ih (next_lt _ i)
    cases sync with
    | false =>
      have allowed : valid (.rom r (.zero (r.mask.cat i))) := by cases r.mask.cat i <;> simp [valid,slow,symbols]
      exact (send allowed (zero_ok (gate r) hi z n)).chain next
    | true =>
      have allowed : valid (.rom r (.sync (r.mask.cat i) false)) := by cases r.mask.cat i <;> simp [valid,slow,symbols]
      exact (send allowed (sync_zero (gate r) hi z n)).chain next

private theorem finish (r : R) (slow : r ∈ slowRules) {n : Nat} (enough : r.fee≤n) {i : Nat} (hi : i<r.mask.span)
    (k : Nat) (pos : 0<k) (endAt : (i+k*(n+1))%r.mask.span=0) :
    Sends (smear (gate r).sync (r.mask.rom i) n n) (point (dest r) (n-r.fee) (n-r.fee)) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    let j := (i+n)%r.mask.span
    have hj := Nat.mod_lt (i+n) (by have := r.mask.two_le;omega : 0<r.mask.span)
    apply (scanZeros r slow true hi n n).chain
    by_cases last : j+1=r.mask.span
    · have flag : r.mask.cat j=.last := by simp [Mask.cat,last]
      have move := leave_head (gate r) flag n
      have shift := (Network.shifts (dest r) n r.fee (g_ok r .yes).2.2.2.2).1 enough
      exact send (x := .rom r .leave) (by simp [valid,slow,symbols])
        (physicalWordAction_cons_sameLine codingPrime _ _ move shift)
    · have neq : r.mask.cat j≠.last := by simp [Mask.cat,last];split <;> decide
      have allowed : valid (.rom r (.sync (r.mask.cat j) true)) := by
        cases h : r.mask.cat j <;> simp [valid,slow,symbols,h] at neq ⊢
      have e : (r.mask.next j+k*(n+1))%r.mask.span=0 := by
        rw [Mask.next,Nat.mod_add_mod,Nat.add_assoc,show j+ (1+k*(n+1))=(i+n)%r.mask.span+(1+k*(n+1)) by rfl,
          Nat.mod_add_mod]
        rw [Nat.succ_mul] at endAt
        convert endAt using 2 ; omega
      have kp : 0<k := by
        by_contra! hk
        have hd := r.mask.two_le
        have z : r.mask.next j=0 := by simpa [show k=0 by omega,Nat.mod_eq_of_lt (next_lt _ _)] using e
        rw [Mask.next,Nat.mod_eq_of_lt (by dsimp [j] at last ⊢;omega)] at z
        omega
      exact (send allowed (sync_mark (gate r) hj n)).chain (ih (next_lt _ _) kp e)

theorem emit_filter {r : R} (slow : r ∈ slowRules) {n : Nat} (hn : 0<n) (ok : r.mask.allowed (n%period)=true)
    (enough : r.fee≤n) : Sends (point (phase r.src) n n) (point (dest r) (n-r.fee) (n-r.fee)) := by
  cases n with
  | zero => omega
  | succ n =>
    let m := r.mask
    let j := (1+n)%m.span
    have hj : j<m.span := Nat.mod_lt _ (by have := m.two_le;omega)
    have off : m.allowed (m.span-1)=false := by
      simp [m,R.mask,show period-1+1=period by decide]
    have yes : m.cat j=.yes := cat_if m (by change r.mask.allowed ((1+n)%period)=true; rw [Nat.add_comm];exact ok) off
    have hmod : (m.next j+(m.span-1)*(n+1+1))%m.span=0 := by
      rw [Mask.next,Nat.mod_add_mod,Nat.add_assoc,show j+(1+(m.span-1)*(n+1+1))=
        (1+n)%m.span+(1+(m.span-1)*(n+1+1)) from rfl,Nat.mod_add_mod]
      have eq : (1+n)+(1+(m.span-1)*(n+1+1))=m.span*(n+1+1) := by
        rw [← show (m.span-1+1)*(n+1+1)=m.span*(n+1+1) by rw [Nat.sub_add_cancel (by have := m.two_le;omega)]]
        rw [Nat.add_mul];omega
      simp [eq]
    have hi := m.two_le
    exact (send (x := .rom r .enter) (by simp [valid,slow,symbols]) (enter_ok _ n)).chain
      ((scanZeros r slow false hi n (n+1)).chain
        ((send (x := .rom r .accept) (by simp [valid,slow,symbols]) (accept_ok _ hj yes _)).chain
          (finish r slow enough (next_lt m j) _ (by omega : 0<m.span-1) hmod)))

end Planar.Small
