import Planar.Small

/-! An arbitrary successful physical word must pass the selected residue test. -/

namespace Planar.Small
open Mortality Mortality.Compiler FixedAllocation Tape ROM Store
open Planar.Network (play point_nz shifts)
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

private theorem sync_only {x : Atom} {r : R} (h : x.role=.sync r) :
    (∃ c b, x=.rom r (.sync c b)) ∨ x=.rom r .leave := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom k p =>
    cases p <;> simp [Small.Pass.role] at h ⊢ <;> subst k <;> simp
    rename_i c b; cases b <;> simp

private theorem test_only {x : Atom} {r : R} (h : x.role=.inspect r) :
    (∃ c, x=.rom r (.zero c)) ∨ x=.rom r .accept := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom k p => cases p <;> simp [Small.Pass.role] at h ⊢ <;> subst k <;> simp

theorem at_bound {x : Atom} {m : Mode} (h : x.role=.bound m) :
    (∃ r : R, x=.rom r .enter ∧ r.src=m) ∨ (x=.select ∧ m=.high) := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom k p => cases p <;> simp [Small.Pass.role] at h ⊢; exact h
  case select => exact h.symm

private theorem decode_digit {a b : Cat} {z : Nat} {bit : Bool}
    (h : a.d+digit z=b.d+(if bit then 1 else 0)) : a=b ∧ (z=0 ↔ bit=true) := by
  have hd : digit z = if z=0 then 1 else 0 := by cases z <;> simp [digit]
  have eq := cat_digit (u := decide (z=0)) (v := bit) (by simpa [hd] using h)
  exact ⟨eq.1,by rw [←eq.2];simp⟩

/-- Unconsumed suffix after an authenticated filter run. -/
structure Read (r : R) (n len g : Nat) where
  enough : r.fee ≤ n
  /-- Suffix remaining after the filter. -/
  rest : List Atom
  shorter : rest.length < len
  path : Trace rest (point (dest r) (n-r.fee) (n-r.fee)) g

private theorem parse_sync {r : R} {i z n g : Nat} (hi : i<r.mask.span) {w : List Atom}
    (p : Trace w (smear (gate r).sync (r.mask.rom i) z n) g) : Nonempty (Read r n w.length g) := by
  induction w generalizing i z with
  | nil =>
    have eq := p.nilRole (g_ok r).2.2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r).2.1] at eq; contradiction
  | cons x xs ih =>
    have ⟨place,dig⟩ := p.matching (g_ok r).2.2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r).2.1] at place
    rcases sync_only place.symm with ⟨c,b,rfl⟩ | rfl
    · have dec := decode_digit (b := c) (bit := b) dig
      obtain rfl := dec.1
      cases b with
      | false =>
        cases z with
        | zero => simp at dec
        | succ z =>
          obtain ⟨out⟩ := ih (next_lt _ _) (p.peel (sync_zero _ hi z n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
          exact ⟨{out with shorter := by have := out.shorter; simp; omega}⟩
      | true =>
        obtain rfl : z=0 := dec.2.mpr rfl
        obtain ⟨out⟩ := ih (next_lt _ _) (p.peel (sync_mark _ hi n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
        exact ⟨{out with shorter := by have := out.shorter; simp; omega}⟩
    · have dec := decode_digit (b := .last) (bit := true) dig
      obtain rfl : z=0 := dec.2.mpr rfl
      let cut := List.replicate r.fee (letter (dest r) (dest r) 0 1 (-1))
      have full : Network.Live ([(gate r).hd .leave] ++ (cut ++ expand xs)) (smear (gate r).sync (r.mask.rom i) 0 n) (point (phase .high) g g) := by
        simpa [expand,Atom.word,Gate.word,cut,gate] using p.live
      have after := full.rest (leave_head _ dec.1 n) (point_nz _ _ _)
      have drop := shifts (dest r) n r.fee (g_ok r).2.2.2.2
      have h := drop.2 after.prefix
      exact ⟨⟨h,xs,by simp,⟨fun a ha => p.ok a (List.mem_cons_of_mem _ ha),
        after.rest (drop.1 h) (point_nz _ _ _)⟩⟩⟩

private theorem parse_test {r : R} {i z n g : Nat} (hi : i<r.mask.span) {w : List Atom}
    (p : Trace w (smear (gate r).test (r.mask.rom i) z n) g) :
    r.mask.allowed ((i+z)%r.mask.span)=true ∧ Nonempty (Read r n w.length g) := by
  induction w generalizing i z with
  | nil =>
    have eq := p.nilRole (g_ok r).2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r).1] at eq; contradiction
  | cons x xs ih =>
    obtain ⟨place,dig⟩ := p.matching (g_ok r).2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r).1] at place
    rcases test_only place.symm with ⟨c,rfl⟩ | rfl
    · have dec := decode_digit (b := c) (a := r.mask.cat i) (z := z) (bit := false) (by simpa [Atom.digit,ROM.low] using dig)
      obtain rfl := dec.1
      cases z with
      | zero => simp at dec
      | succ z =>
        obtain ⟨ok,⟨out⟩⟩ := ih (next_lt _ _) (p.peel (zero_ok _ hi z n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
        exact ⟨by simpa [Mask.next,Nat.mod_add_mod,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ok,
          ⟨{out with shorter := by have := out.shorter; simp;omega}⟩⟩
    · have dec := decode_digit (b := .yes) (bit := true) dig
      obtain rfl : z=0 := dec.2.mpr rfl
      obtain ⟨out⟩ := parse_sync (next_lt _ _) (p.peel (accept_ok _ hi dec.1 n)
        (tag _ _ _ _ _ (next_lt _ _)).local.1)
      exact ⟨by simpa [Nat.mod_eq_of_lt hi] using cat_yes _ dec.1,
        ⟨{out with shorter := by have := out.shorter; simp;omega}⟩⟩

theorem parse_filter {r : R} {n g : Nat} {w : List Atom}
    (p : Trace (.rom r .enter::w) (point (phase r.src) n n) g) :
    r.mask.allowed (n%period)=true ∧ Nonempty (Read r n (w.length+1) g) := by
  have dig := (p.matching (phase_ok _).2 (tagged _ _ _)).2
  cases n with
  | zero => norm_num [digit,Atom.digit,ROM.low] at dig
  | succ n =>
    have hi : 1<r.mask.span := r.mask.two_le
    obtain ⟨ok,⟨out⟩⟩ := parse_test hi (p.peel (enter_ok _ n) (tag _ _ _ _ _ hi).local.1)
    exact ⟨by change r.mask.allowed ((n+1)%r.mask.span)=true; rw [Nat.add_comm]; exact ok,⟨{out with shorter := by have := out.shorter;omega}⟩⟩

end Planar.Small
