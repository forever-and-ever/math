import Planar.FastDispatch

/-! Equivalence between packed-program runs and physical interpreter words. -/

namespace Planar.Small
open Mortality Mortality.Compiler Mortality.OneCounter FixedAllocation Tape ROM Store
open Planar.Network (A ariths point_nz play core_witness)
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

/-- Unary projective representative of a packed boundary. -/
def atMode (s : Mode × Nat) := point (phase s.1) s.2 s.2

theorem parse {w : List Atom} {m : Mode} {n g : Nat} (p : Trace w (point (phase m) n n) g) :
    Reaches Store.Step (m,n) (.high,g) := by
  induction hk : w.length using Nat.strong_induction_on generalizing w m n with
  | h k ih =>
    cases w with
    | nil =>
      have where' := p.nilRole (phase_ok m).2 (tagged _ _ _)
      rw [(phase_ok m).1] at where'
      cases where'
      obtain rfl := Network.length_injective p.live.action
      exact .refl _
    | cons a xs =>
      have place := (p.matching (phase_ok m).2 (tagged _ _ _)).1
      rw [(phase_ok m).1] at place
      obtain ⟨r,src,allows,⟨rd⟩⟩ : ∃ r : R, r.src=m ∧ r.mask.allowed (n%period)=true ∧
          Nonempty (Read r n (xs.length+1) g) := by
        rcases at_bound place.symm with ⟨r,rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact ⟨r,rfl,parse_filter p⟩
        · obtain ⟨o,ok,rd⟩ := parse_dispatch p
          exact ⟨.call o,rfl,ok,rd⟩
      subst m
      have small : rd.rest.length < k := hk ▸ rd.shorter
      cases r with
      | call o =>
        obtain ⟨y,rest,ev,short,after⟩ := invoke rd.path
        have one : Store.Step ((R.call o).src,n) (.high,y) :=
          ⟨.call o,rfl,rfl,allows,rd.enough,ev⟩
        exact (Reaches.single one).trans (ih _ (Nat.lt_trans short small) after rfl)
      | high =>
        have one : Store.Step ((R.high).src,n) ((R.high).dst,n-(R.high).fee) :=
          ⟨.high,rfl,rfl,allows,rd.enough,rfl⟩
        exact (Reaches.single one).trans (ih _ small rd.path rfl)
      | low =>
        have one : Store.Step ((R.low).src,n) ((R.low).dst,n-(R.low).fee) :=
          ⟨.low,rfl,rfl,allows,rd.enough,rfl⟩
        exact (Reaches.single one).trans (ih _ small rd.path rfl)
      | choose =>
        have one : Store.Step ((R.choose).src,n) ((R.choose).dst,n-(R.choose).fee) :=
          ⟨.choose,rfl,rfl,allows,rd.enough,rfl⟩
        exact (Reaches.single one).trans (ih _ small rd.path rfl)
      | «seal» =>
        have one : Store.Step ((R.«seal»).src,n) ((R.«seal»).dst,n-(R.«seal»).fee) :=
          ⟨.«seal»,rfl,rfl,allows,rd.enough,rfl⟩
        exact (Reaches.single one).trans (ih _ small rd.path rfl)

private theorem send_ops {a : A} {x y : Nat} (hx : 4≤x) (hy : 4≤y) (ev : Address.run a.op x y) :
    Sends (point a.input x x) (point a.output y y) := by
  obtain ⟨w,over,act⟩ := core_witness hx hy ev
  refine ⟨w.map (Atom.op a),?_,by simpa only [expand_ops] using act⟩
  intro l hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  exact over z hz

private theorem drain (z n : Nat) : Sends (point Network.growScan z n) (point A.two.output n n) := by
  induction z with
  | zero => exact send (x := .finish) trivial (marker _ _ _)
  | succ z ih => exact (send (x := .loop) trivial (zero _ _ _ _)).chain ih

theorem emit_call (o : Store.O) {x y : Nat} (hx : 4≤x) (hy : 4≤y+1) (ev : o.exec x (y+1)) :
    Sends (point (O.input o) x x) (point (phase .high) y y) := by
  have back (a : A) : Sends (point a.output (y+1) (y+1)) (point (phase .high) y y) :=
    send (x := .back a) trivial (shrink _ _ _)
  cases o with
  | half => exact (send_ops (a := .half) hx hy ev).chain (back _)
  | third => exact (send_ops (a := .third) hx hy ev).chain (back _)
  | two => exact (send_ops (a := .two) hx hy ev).chain (back _)
  | three => exact (send_ops (a := .three) hx hy ev).chain (back _)
  | hold | advance =>
    cases x with
    | zero => omega
    | succ x =>
      have eq : x+1+(2*C+1)=y+1 := by change y+1=x+1+2*C+1 at ev;omega
      exact (send (x := .start) trivial (Tape.grow _ _ x (2*C+1))).chain
        ((drain x _).chain (eq.symm ▸ back A.two))

theorem send_step {s t : Mode × Nat} (step : Emission s t) : Sends (atMode s) (atMode t) := by
  obtain ⟨r,hs,ht,allows,enough,ev,pos,margin⟩ := step
  cases s with | mk m x =>
    cases t with | mk m' y =>
      dsimp at hs ht;subst m;subst m'
      cases r with
      | call o =>
        have high := margin o rfl
        exact (emit_dispatch o pos allows enough).chain (emit_call o high.1 high.2 ev)
      | high =>
        have path := emit_filter (r := R.high) (by decide) pos allows enough
        exact (show x-(R.high).fee=y from ev) ▸ path
      | low =>
        have path := emit_filter (r := R.low) (by decide) pos allows enough
        exact (show x-(R.low).fee=y from ev) ▸ path
      | choose =>
        have path := emit_filter (r := R.choose) (by decide) pos allows enough
        exact (show x-(R.choose).fee=y from ev) ▸ path
      | «seal» =>
        have path := emit_filter (r := R.«seal») (by decide) pos allows enough
        exact (show x-(R.«seal»).fee=y from ev) ▸ path

theorem send_run {s t : Mode × Nat} (h : Reaches Emission s t) : Sends (atMode s) (atMode t) := by
  induction h with
  | refl => exact Sends.refl _
  | tail _ edge ih => exact ih.chain (send_step edge)

end Planar.Small
