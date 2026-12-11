import Planar.Small

/-! An arbitrary successful physical word must pass the selected residue test. -/

namespace Planar.Small
open Mortality Mortality.Compiler FixedAllocation Tape ROM Store
open Planar.Network (play point_nz shifts)
set_option maxRecDepth 25000
set_option maxHeartbeats 130000

private theorem sync_only {x : Atom} {k : R} (h : x.role=.sync k) :
    (∃ s c b, x=.rom s (.sync c b) ∧ Pass.owner s c=k) ∨ x=.rom k .leave := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p =>
    cases p <;> simp [Small.Pass.role] at h ⊢
    case sync c b => exact ⟨c,by cases b <;> simp,h⟩
    case leave => exact h

private theorem test_only {x : Atom} {k : R} (h : x.role=.inspect k) :
    (∃ s c, x=.rom s (.zero c) ∧ Pass.owner s c=k) ∨ ∃ s, x=.rom s .accept := by
  cases x <;> simp [Atom.role] at h ⊢
  case rom r p => cases p <;> simp [Small.Pass.role] at h ⊢; exact h

private theorem zero_alias {s r : R} (c : Cat) (h : Pass.owner s c=Pass.owner r c) :
    (gate s).word (.zero c)=(gate r).word (.zero c) := by
  cases c with
  | yes | no => simp [gate,Gate.word,Gate.hd,Mask.read,Mask.code,Mask.offset]
  | last => exact (show s=r from h) ▸ rfl

private theorem sync_alias {s r : R} (c : Cat) (b : Bool) (h : Pass.owner s c=Pass.owner r c) :
    (gate s).word (.sync c b)=(gate r).word (.sync c b) := by
  cases c with
  | yes | no => simp [gate,Gate.word,Gate.hd,Mask.read,Mask.code,Mask.offset]
  | last => exact (show s=r from h) ▸ rfl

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

private theorem peelAlias {a : Atom} {w : List Atom} {s t : Vec2} {g : Nat} {b : Block}
    (p : Trace (a::w) s g) (eq : a.word=b) (h : SameLine (play b s) t) (nz : t.Nonzero) :
    Trace w t g := p.peel (eq.symm ▸ h) nz

private theorem parse_sync {r : R} {i z n g : Nat} (hi : i<r.mask.span) {w : List Atom}
    (p : Trace w (smear (gate r).sync (r.mask.rom i) z n) g) : Nonempty (Read r n w.length g) := by
  induction w generalizing i z with
  | nil =>
    have eq := p.nilRole (g_ok r (r.mask.cat i)).2.2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r (r.mask.cat i)).2.1] at eq; contradiction
  | cons x xs ih =>
    have ⟨place,dig⟩ := p.matching (g_ok r (r.mask.cat i)).2.2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r (r.mask.cat i)).2.1] at place
    rcases sync_only place.symm with ⟨s,c,b,rfl,owner⟩ | rfl
    · have dec := decode_digit (b := c) (bit := b) dig
      obtain rfl := dec.1
      cases b with
      | false =>
        cases z with
        | zero => simp at dec
        | succ z =>
          obtain ⟨out⟩ := ih (next_lt _ _) (peelAlias p (sync_alias (r.mask.cat i) false owner) (sync_zero (gate r) hi z n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
          exact ⟨{out with shorter := by have := out.shorter; simp; omega}⟩
      | true =>
        obtain rfl : z=0 := dec.2.mpr rfl
        obtain ⟨out⟩ := ih (next_lt _ _) (peelAlias p (sync_alias (r.mask.cat i) true owner) (sync_mark (gate r) hi n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
        exact ⟨{out with shorter := by have := out.shorter; simp; omega}⟩
    · have dec := decode_digit (b := .last) (bit := true) dig
      obtain rfl : z=0 := dec.2.mpr rfl
      simp only [dec.1,Pass.owner] at p
      let cut := List.replicate r.fee (letter (dest r) (dest r) 0 1 (-1))
      have full : Network.Live ([(gate r).hd .leave] ++ (cut ++ expand xs)) (smear (gate r).sync (r.mask.rom i) 0 n) (point (phase .high) g g) := by
        simpa [expand,Atom.word,Gate.word,cut,gate] using p.live
      have after := full.rest (leave_head _ dec.1 n) (point_nz _ _ _)
      have drop := shifts (dest r) n r.fee (g_ok r (r.mask.cat i)).2.2.2.2
      have h := drop.2 after.prefix
      exact ⟨⟨h,xs,by simp,⟨fun a ha => p.ok a (List.mem_cons_of_mem _ ha),
        after.rest (drop.1 h) (point_nz _ _ _)⟩⟩⟩

private theorem parse_test {r : R} {i z n g : Nat} (hi : i<r.mask.span) {w : List Atom}
    (p : Trace w (smear (gate r).test (r.mask.rom i) z n) g) :
    r.mask.allowed ((i+z)%r.mask.span)=true ∧ Nonempty (Read r n w.length g) := by
  induction w generalizing i z with
  | nil =>
    have eq := p.nilRole (g_ok r (r.mask.cat i)).2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r (r.mask.cat i)).1] at eq; contradiction
  | cons x xs ih =>
    obtain ⟨place,dig⟩ := p.matching (g_ok r (r.mask.cat i)).2.2.1 (tag _ _ _ _ _ hi)
    rw [(g_ok r (r.mask.cat i)).1] at place
    rcases test_only place.symm with ⟨s,c,rfl,owner⟩ | ⟨s,rfl⟩
    · have dec := decode_digit (b := c) (a := r.mask.cat i) (z := z) (bit := false) (by simpa [Atom.digit,ROM.low] using dig)
      obtain rfl := dec.1
      cases z with
      | zero => simp at dec
      | succ z =>
        obtain ⟨ok,⟨out⟩⟩ := ih (next_lt _ _) (peelAlias p (zero_alias (r.mask.cat i) owner) (zero_ok (gate r) hi z n) (tag _ _ _ _ _ (next_lt _ _)).local.1)
        exact ⟨by simpa [Mask.next,Nat.mod_add_mod,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ok,
          ⟨{out with shorter := by have := out.shorter; simp;omega}⟩⟩
    · have dec := decode_digit (b := .yes) (bit := true) dig
      obtain rfl : z=0 := dec.2.mpr rfl
      obtain ⟨out⟩ := parse_sync (next_lt _ _) (peelAlias p (b := (gate r).word .accept) rfl (accept_ok (gate r) hi dec.1 n)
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
