import MatrixMortality.DigitAlarm

/-!
# Forced prefix of an unrestricted digit word

The hypotheses on the alphabet are local to a single digit. Its
difference from C/y either proposes an ordinary link out of y or
has a forbidden residue. The latter can work only at timeout.
-/

namespace MatrixMortality.Digit

/-- A digit alphabet with its ordinary links. -/
structure Atlas (F : Type) [Field F] where
  /-- Local observer. -/
  p : Lens F
  /-- Common numerator. -/
  C : ℚ
  nz : C ≠ 0
  key : Sees p C⁻¹ 0
  /-- Allowed digits. -/
  digit : ℚ → Prop
  /-- Label of a digit. -/
  tag : ℚ → F
  /-- Label of the input point. -/
  finish : F
  /-- All allowed labels, including the finish. -/
  live : F → Prop
  final : live finish
  advertised : ∀ d, digit d → live (tag d) ∧ tag d ≠ 0 ∧ Sees p (d/C) (tag d)⁻¹
  /-- Nominal value and residue of an ordinary or pulse position. -/
  node : ℚ → F → Prop
  placed : ∀ y a, node y a → Sees p y a ∧ a ≠ 0 ∧ a ≠ finish
  /-- Ordinary links between nominal positions. -/
  link : ℚ → ℚ → Prop
  screen : ∀ y a d, node y a → digit d → tag d = a →
    ∃ b, Sees p (C/y-d) b ∧ (live b → link y (C/y-d) ∧ node (C/y-d) b)

variable {F : Type} [Field F] {g : Atlas F} {a b k : F}
  {y x V d : ℚ} {w : List ℚ} {n : ℕ}

namespace Atlas

/-- Act on the input point in matrix order. -/
def read (g : Atlas F) (x : ℚ) : List ℚ → ℚ
  | [] => x
  | d :: w => g.C/(d+g.read x w)

private theorem lead (hd : g.digit d) (tail : Sees g.p (g.read x w) b) :
    Sees g.p (g.read x (d :: w)) (g.tag d) := by
  obtain ⟨-,hn,hs⟩ := g.advertised d hd
  simpa only [read,inv_inv] using Sees.advertise g.key hs (inv_ne_zero hn) tail

theorem visible (hx : Sees g.p x g.finish) (hw : ∀ e ∈ w, g.digit e) :
    ∃ c, g.live c ∧ Sees g.p (g.read x w) c := by
  induction w with
  | nil => exact ⟨_,g.final,hx⟩
  | cons d w ih =>
    have hd := hw d List.mem_cons_self
    obtain ⟨c,-,hc⟩ := ih (fun e he => hw e (List.mem_cons_of_mem d he))
    exact ⟨_,(g.advertised d hd).1,lead hd hc⟩

/-- A path of ordinary links, with the leading coefficient carried along. -/
inductive Path (g : Atlas F) :
    ℚ → F → ℚ → F → List ℚ → ℚ → F → ℚ → F → Prop
  | nil {y V : ℚ} {a k : F} : Path g y a V k [] y a V k
  | step {y V z d t W : ℚ} {a k b c h : F} {w : List ℚ} (src : g.node y a) (edge : g.link y z)
      (dest : g.node z b) (digit : d = g.C/y-z)
      (rest : Path g z b (tick g.C y V) (-(a^2*k)) w t c W h) :
      Path g y a V k (d :: w) t c W h

private theorem strip (hx : Sees g.p x g.finish) (hw : ∀ e ∈ w, g.digit e)
    (pos : g.node y a) (scale : Sees g.p (V/g.C^(n+2)) k) (hk : k ≠ 0)
    (hit : g.read x w = chart g.C y V) :
    ∃ d tail b, w = d :: tail ∧ g.tag d = a ∧ Sees g.p (g.C/y-d) b ∧
      (g.live b → g.link y (g.C/y-d) ∧ g.node (g.C/y-d) b) ∧
      g.read x tail = peel g.C d (chart g.C y V) := by
  obtain ⟨hy,ha,endp⟩ := g.placed y a pos
  have start : Sees g.p (g.read x w) a := by
    rw [hit]
    exact (alarm g.key g.nz hy ha hy scale hk).1
  cases w with
  | nil => exact False.elim (endp (start.unique hx))
  | cons d w =>
    obtain ⟨b,-,hb⟩ := visible hx (fun e he => hw e (List.mem_cons_of_mem d he))
    have hd := hw d List.mem_cons_self
    have tag := (lead hd hb).unique start
    obtain ⟨c,hc,rule⟩ := g.screen y a d pos hd tag
    refine ⟨d,w,c,rfl,tag,hc,rule,?_⟩
    rw [← hit,peel,read,div_div_cancel₀ g.nz,add_sub_cancel_left]

/-- Any successful word has an ordinary prefix of exactly the reserved
length. At the following digit the coefficient alters the residue test. -/
theorem parse (hx : Sees g.p x g.finish) (hw : ∀ e ∈ w, g.digit e)
    (pos : g.node y a) (scale : Sees g.p (V/g.C^(n+2)) k) (hk : k ≠ 0)
    (hit : g.read x w = chart g.C y V) :
    ∃ pre z c W h d tail b, w = pre ++ d :: tail ∧ pre.length = n ∧
      Path g y a V k pre z c W h ∧ g.node z c ∧ g.tag d = c ∧
      Sees g.p (W/g.C^2) h ∧ h ≠ 0 ∧ Sees g.p (g.C/z-d) b ∧
      g.live (b+1/(c^2*h)) ∧ Sees g.p (g.read x tail) (b+1/(c^2*h)) ∧
      g.read x tail = peel g.C d (chart g.C z W) := by
  induction n generalizing w y a V k with
  | zero =>
    obtain ⟨d,t,b,rfl,tag,hb,-,rest⟩ := strip hx hw pos scale hk hit
    obtain ⟨hy,ha,-⟩ := g.placed y a pos
    have flash := (alarm g.key g.nz hy ha hb scale hk).2.2.2
    have ht : Sees g.p (g.read x t) (b+1/(a^2*k)) := by
      rw [rest]
      simpa only [sub_sub_cancel, pow_zero] using flash
    obtain ⟨c,live,hc⟩ := visible hx (fun e he => hw e (List.mem_cons_of_mem d he))
    exact ⟨[],y,a,V,k,d,t,b,rfl,rfl,.nil,pos,tag,scale,hk,hb,hc.unique ht ▸ live,ht,rest⟩
  | succ n ih =>
    obtain ⟨d,t,b,rfl,-,hb,rule,rest⟩ := strip hx hw pos scale hk hit
    obtain ⟨hy,ha,-⟩ := g.placed y a pos
    obtain ⟨-,next,eq,signal⟩ := alarm g.key g.nz hy ha hb scale hk
    have alive : ∀ e ∈ t, g.digit e := fun e he => hw e (List.mem_cons_of_mem d he)
    have ht : Sees g.p (g.read x t) b := by
      rw [rest]
      simpa only [sub_sub_cancel, zero_pow (Nat.succ_ne_zero n), zero_div, add_zero] using signal
    obtain ⟨c,live,hc⟩ := visible hx alive
    obtain ⟨edge,dest⟩ := rule (hc.unique ht ▸ live)
    have nh : g.read x t = chart g.C (g.C/y-d) (tick g.C y V) := by
      simpa only [sub_sub_cancel,← rest] using eq
    obtain ⟨pre,z,s,W,h,e,tail,j,rfl,len,path,last⟩ :=
      ih alive dest next (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ ha) hk)) nh
    exact ⟨d :: pre,z,s,W,h,e,tail,j,rfl,by simp [len],
      .step pos edge dest (sub_sub_cancel _ _).symm path,last⟩

end Atlas

end MatrixMortality.Digit
