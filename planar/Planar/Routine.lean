import Planar.Trace

namespace Planar.Network
open Mortality Mortality.Compiler FixedAllocation Tape Address
set_option maxRecDepth 12000

private theorem singleton_digit {q z n g : Nat} {a : Atom} {l : PhysicalTemplate} {ws : List Atom}
    (p : Trace (a::ws) (point q z n) g) (eq : a.word=[l])
    (bound : q<totalPhaseCount) (src : l.sourcePhase=q) (res : ReservedDigit l.digit) :
    digit z=l.digit := by
  have s : AllStatesLocal codingPrime (l::expand ws) (point q z n) := by
    simpa only [expand,List.flatMap_cons,eq,List.singleton_append] using p.live.inside
  exact (match_tag bound (src ▸ bound) res s).2

private theorem consume_back {a : A} {n g : Nat} {w : List Atom}
    (p : Trace w (point a.output n n) g) :
    ∃ rest, 0<n ∧ rest.length < w.length ∧ Trace rest (point root (n-1) (n-1)) g := by
  have bound : a.output<totalPhaseCount := by cases a <;> decide
  cases w with
  | nil => have h := p.empty_zone bound; rw [output_zone] at h; contradiction
  | cons x xs =>
    have place := p.where bound
    rw [output_zone] at place
    cases x <;> simp [Atom.zone] at place
    case back b =>
      subst b
      cases n with
      | zero =>
        have h := singleton_digit p rfl bound rfl (by simp [letter, ReservedDigit])
        norm_num [digit,letter] at h
      | succ n => exact ⟨xs,by omega,by simp,p.peel (shrink _ _ n) (point_nz _ _ _)⟩

private theorem grow_scan {z n g : Nat} {w : List Atom} (p : Trace w (point growScan z n) g) :
    ∃ rest, rest.length<w.length ∧ Trace rest (point A.two.output n n) g := by
  induction w generalizing z with
  | nil =>
    have h := p.empty_zone (by decide)
    exact False.elim ((by decide : zone growScan ≠ .ready) h)
  | cons x xs ih =>
    have place := p.where (by decide)
    rw [show zone growScan=.growing by decide] at place
    cases x <;> simp [Atom.zone] at place
    case growLoop =>
      cases z with
      | zero =>
        have h := singleton_digit p rfl (by decide) rfl (by simp [letter,ReservedDigit])
        norm_num [digit,letter] at h
      | succ z =>
        obtain ⟨r,hr,ok⟩ := ih (p.peel (zero growScan growScan z n) (point_nz _ _ _))
        exact ⟨r, by simp; omega, ok⟩
    case growEnd =>
      cases z with
      | zero => exact ⟨xs,by simp,p.peel (marker _ _ n) (point_nz _ _ _)⟩
      | succ z =>
        have h := singleton_digit p rfl (by decide) rfl (by simp [letter,ReservedDigit])
        norm_num [digit,letter] at h

private theorem consume_arith {a : A} {n g : Nat} {w : List Atom}
    (p : Trace w (point a.input n n) g) :
    ∃ y rest, run a.op n y ∧ 0<y ∧ rest.length<w.length ∧ Trace rest (point root (y-1) (y-1)) g := by
  have bound : a.input<totalPhaseCount := by cases a <;> decide
  cases w with
  | nil => have h := p.empty_zone bound; rw [input_zone] at h; contradiction
  | cons x xs =>
    have place := p.where bound
    rw [input_zone] at place
    cases x <;> simp [Atom.zone] at place
    case localOp b l =>
      subst b
      obtain ⟨y,r,ev,hr,valid,live⟩ := consume_core p.ok p.live
      obtain ⟨rest,pos,short,back⟩ := consume_back (a := a) (n := y) (w := r) ⟨valid,live⟩
      exact ⟨y,rest,ev,pos,Nat.lt_trans short hr,back⟩

theorem consume_routine {k : Core} {n g : Nat} {w : List Atom} (p : Trace w (point (input k) n n) g) :
    ∃ y rest, run k n y ∧ 0<y ∧ rest.length<w.length ∧ Trace rest (point root (y-1) (y-1)) g := by
  cases k with
  | half => exact consume_arith (a := .half) p
  | third => exact consume_arith (a := .third) p
  | two => exact consume_arith (a := .two) p
  | three => exact consume_arith (a := .three) p
  | grow =>
    cases w with
    | nil => exact False.elim ((by decide : zone growSource ≠ .ready) (p.empty_zone (by decide)))
    | cons x xs =>
      have place := p.where (by decide)
      rw [show zone (input .grow)=.grow by decide] at place
      cases x <;> simp [Atom.zone] at place
      cases n with
      | zero =>
        have h := singleton_digit p rfl (by decide) rfl (by simp [letter,ReservedDigit])
        norm_num [digit,letter] at h
      | succ n =>
        obtain ⟨r,hr,after⟩ := grow_scan (p.peel (grow growSource growScan n (stride+1)) (point_nz _ _ _))
        obtain ⟨rest,pos,short,back⟩ := consume_back after
        exact ⟨n+1+(stride+1),rest,by simp [run,Nat.add_assoc],pos,by simp;omega,back⟩

end Planar.Network
