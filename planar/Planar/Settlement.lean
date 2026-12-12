import Planar.Motion

/-!
# Authentication of arithmetic calls

The column equation excludes the calibration path as a source. In the
program, the slot equation puts every destination below the bars and
rules out every source except a tooth.
-/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve Locks
variable {g : Gauge} {w c n m x y j l s t d : Nat} {r : Ratio}

/-- The intended key and landing line satisfy the physical equation. -/
theorem discharge (src : g.Code n (g.level x l) (ramp+key r t))
    (dst : g.Code m (g.level y j) (ramp+input t)) (act : Effect r x y)
    (seat : r.num*l=r.den*j+r.num*launch) : g.Call r n m := by
  have col : r.den*input t+r.num*origin r=r.num*key r t := by
    cases r <;> simp only [Ratio.den,Ratio.num,input,origin,key,pitch] <;> ring
  have cost := (g.priced r).2
  unfold Code level at src dst
  unfold stride at cost
  unfold Call
  linarith only [cost,col,congrArg (g.width * ·) seat,
    congrArg (g.width*g.slots * ·) (show r.den*(y+1)=r.num*(x+1) from act),
    congrArg (r.num * ·) src,congrArg (r.den * ·) dst]

private theorem noAxis (r : Ratio) (c : Nat)
    (col : r.den*ramp+r.num*c=r.num*(ramp+origin r)) : False := by
  cases r <;> norm_num [Ratio.den,Ratio.num,ramp,origin] at col <;> omega

/-- A jump from a locked prefix would have to land well inside
the calibration path. Its first lock already rules this out. -/
private theorem skipLocked (lock : Locked w c) (code : g.Code n w c)
    (op : g.Call r n m) (ok : g.Legal m) : False := by
  have small := lock.small
  unfold ramp at small
  cases op.landing code (by unfold ramp goal; omega) ok with
  | axis align => exact noAxis r c align
  | @path i lo hi col _ test =>
    have live : 0<c ∧ 3*launch < i-1 := by
      cases r <;> norm_num [Ratio.den,Ratio.num,origin,launch,ramp] at col ⊢ <;> omega
    have initial := (Nat.gcd_dvd_left anchor (i-1)).trans (lock.anchored live.1)
    have zero := (dvd_mul_of_dvd_right initial r.num).modEq_zero_nat
    exact anchor_block r live.2 (by omega) (Nat.modEq_zero_iff_dvd.mp (test.symm.trans zero))
  | comb _ _ col =>
    cases r <;> norm_num [Ratio.den,Ratio.num,origin,ramp] at col <;> omega

private theorem slot_eq {i : Nat} (big : 0 < i) (bound : i≤ramp)
    (src : l≤last) (dst : j≤last)
    (slot : r.num*g.level x l ≡ r.den*j+r.num*launch [MOD pin i]) :
    r.num*l=r.den*j+r.num*launch := by
  have eq := ((g.level_pin big bound x l).symm.mul_left r.num).trans slot
  have wide := pin_bound i
  unfold limit ramp at wide
  unfold last at src dst
  exact eq.eq_of_lt_of_lt
    (by cases r <;> simp only [Ratio.num] <;> omega)
    (by cases r <;> simp only [Ratio.num,Ratio.den,launch] <;> omega)

private theorem noReturn (p : g.site x s l c) (lo : 0 < d) (hi : d≤ramp)
    (col : r.den*ramp+r.num*(ramp+c) = r.den*d+r.num*(ramp+origin r))
    (slot : r.num*g.level x l ≡ r.num*launch [MOD pin d]) : False := by
  have same := slot_eq (r := r) (j := 0) lo hi (bounds p).1 (by decide)
    (by simpa using slot)
  have atLine : l=launch := by
    cases r <;> simp only [Ratio.den,Ratio.num] at same <;> omega
  cases p with
  | inputLine =>
    have even := (input_bound s).2
    cases r <;> norm_num [Ratio.den,Ratio.num,origin,ramp] at col <;> omega
  | bar | tooth => unfold row launch at atLine; omega
  | answer =>
    unfold ramp at hi
    cases r <;> norm_num [Ratio.den,Ratio.num,origin,ramp,goal] at col <;> omega

private theorem earned (p : g.site x s l c) (matchKey : c=key r t) (run : Run x s)
    (target : t≤278) (seat : r.num*l=r.den*j+r.num*launch) :
    ∃ y, Effect r x y ∧ Run y t := by
  have bounds := key_bound r target
  cases p with
  | inputLine => have := input_bound s; omega
  | bar =>
    unfold row at seat
    cases r <;> norm_num [Ratio.den,Ratio.num,launch] at seat <;> omega
  | tooth _ req =>
    obtain ⟨e,he,p,mode,test,⟨u,fire⟩,eq⟩ := req
    obtain ⟨rfl,rfl⟩ := key_unique target (Network.bounds he).2.1 (matchKey.symm.trans eq)
    exact ⟨u,effect mode fire,(run.trans (Tests.realize test)).tail ⟨e,he,rfl,rfl,fire⟩⟩
  | answer => unfold goal at matchKey; omega

private theorem tooth (src : g.Code n (g.level x l) (ramp+c))
    (p : g.site x s l c) (run : Run x s) (act : g.Call r n m)
    (q : g.site y t j d) (pos : 0<j)
    (col : r.den*ramp+r.num*(ramp+c)=r.den*(ramp+d)+r.num*(ramp+origin r))
    (slot : r.num*g.level x l ≡ r.den*j+r.num*launch [MOD pin (index j d)]) :
    g.Cursor m := by
  have left := bounds p
  have right := bounds q
  have idx := index_bound right.1 right.2
  have seat := slot_eq idx.1 idx.2.le left.1 right.1 slot
  have low : j<launch := by
    have top := left.1
    unfold last at top
    cases r <;> norm_num [Ratio.den,Ratio.num,launch] at seat ⊢ <;> linarith only [top,seat]
  have small : d<goal := by
    have high := left.2
    unfold goal at high
    cases r <;> norm_num [Ratio.den,Ratio.num,ramp,origin,goal] at col ⊢ <;>
      linarith only [col,high]
  cases q with
  | bar | tooth => unfold row launch at low; omega
  | answer => omega
  | inputLine limit _ _ =>
    have keyEq : c=key r t := by
      cases r <;> norm_num [Ratio.den,Ratio.num,ramp,origin,input,key,pitch] at col ⊢ <;>
        linarith only [col]
    subst c
    obtain ⟨z,update,done⟩ := earned p rfl run limit seat
    have output := g.encode z j right.2
    have canonical := discharge src output update seat
    have same : m=g.pack z j (input t) := by
      cases r <;> simp only [Call,Ratio.den] at act canonical <;> omega
    rw [same]
    exact .comb output (.inputLine limit (by unfold row; unfold launch at low; omega) (by omega)) done

theorem Cursor.pay (state : g.Cursor n) (act : g.Call r n m) (ok : g.Legal m) : g.Cursor m := by
  cases state with
  | path code lock => exact False.elim (skipLocked lock code act ok)
  | @comb x l c s code p run =>
    have bound := Nat.add_le_add_left (bounds p).2 ramp
    cases act.landing code bound ok with
    | axis col => exact False.elim (noAxis _ _ col)
    | path lo hi col slot => exact False.elim (noReturn p lo hi col slot)
    | comb pos q col slot => exact tooth code p run act q pos col slot

end Planar.Street.Gauge
