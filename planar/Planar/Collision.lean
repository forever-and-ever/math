import Planar.Shadow

/-!
# The collision after the second split

A legal guess leaves one of two amplitudes for the later pulse. The
positive amplitude can collide; the negative one cannot take either exit.
-/

namespace Planar.Sieve.Test
open Mortality Compiler Tape Flow
variable (t : Test) {s A B : Int} {f j : Nat}

/-- Two terms of distinct possible orders. Neither coefficient alone has
an exit, so any successful word must encounter their collision. -/
theorem collide (pf : 0 < f) (pj : 0 < j) (unit : ¬P ∣ B)
    (u v : Int) (left : Only (s*u) []) (right : j<f → Only (s*v) [])
    (L R : Int) (eq : A = P^f*L+P^j*R) (lo : P ∣ L-u*B) (hi : P ∣ R-v*B)
    {result : Flow} (tie : f=j → t.run (ray s A B) ⤳ result) :
    t.run (ray s A B) ⤳ check (f=j) result := by
  rcases lt_trichotomy f j with lt | h | gt
  · rw [failed lt.ne]
    refine t.miss pf unit u left (D := L+P^(j-f)*R) ?_ ?_
    · rw [eq, factor lt.le]
      ring
    · rw [show L+P^(j-f)*R-u*B=L-u*B+P^(j-f)*R by ring]
      exact dvd_add lo (dvd_mul_of_dvd_left (power_hit (by omega)) _)
  · rw [passed h]
    exact tie h
  · rw [failed gt.ne']
    refine t.miss pj unit v (right gt) (D := R+P^(f-j)*L) ?_ ?_
    · rw [eq, factor gt.le]
      ring
    · rw [show R+P^(f-j)*L-v*B=R-v*B+P^(f-j)*L by ring]
      exact dvd_add hi (dvd_mul_of_dvd_left (power_hit (by omega)) _)

/-- The two outputs available after a successful second guess. -/
def fifths (a b : Nat) : Flow := fork (check (4 ∣ a) (t.paid .two a)) (t.paid .three b)

/-- The choice digit is a one. Its next two digits cannot begin a
command or a new guess. If they are both zero the long choice can try
to consume two more zeros. -/
private theorem pivotWindow {B : Int} (unit : ¬P ∣ B) (pf : 0 < f) (pj : 0 < j) (h : P ∣ B-1) :
    ∃ ds, Window (ray ink (pivot f j) B) ds ∧
      Window.fits (ink::ds) Key.stop = false ∧
      (enabled (ink::ds) = [.one] ∨ enabled (ink::ds) = [.one,.twins]) := by
  let D := 3+3*x f-3*x j-3*x f*x j-3*y f j
  have eq : pivot f j=P^f*D := by unfold pivot D y x; ring
  have stamp : P ∣ D-3 := by simp (disch := omega) [D,x,y,mod_zero,zero_pow]
  have seen : Sees (ray ink (P*D) B) (3*ink) := by
    have ok : P ∣ D-3*B := by
      rw [show D-3*B=D-3-3*(B-1) by ring]
      exact dvd_sub stamp (dvd_mul_of_dvd_right h _)
    simpa only [zero_add,mul_comm ink 3] using
      wire_sees 0 ink unit (A := P*D) rfl ok
  rw [eq]
  rcases (by omega : f=1 ∨ f=2 ∨ 2<f) with h|h|h
  · rw [h,pow_one]
    exact ⟨[3*ink],.cons seen (.refl _) (.nil _),rfl,.inl rfl⟩
  · rw [h,pow_two,mul_assoc]
    exact ⟨[0,3*ink],.cons (wire_zero _ _ unit (dvd_mul_right _ _)) (cut_zero _ _ _ _)
      (.cons seen (.refl _) (.nil _)),rfl,.inl rfl⟩
  · obtain ⟨k,hk⟩ : ∃ k, f=k+1+1 ∧ 0<k := ⟨f-2,by omega,by omega⟩
    have low := dvd_mul_of_dvd_left (power_hit hk.2) D
    rw [hk.1,pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact ⟨[0,0],.cons (wire_zero _ _ unit (dvd_mul_right _ _)) (cut_zero _ _ _ _)
      (.cons (wire_zero _ _ unit low) (.refl _) (.nil _)),rfl,.inr rfl⟩

private theorem pivotChoice (pf : 0 < f) (pj : 0 < j) (unit : ¬P ∣ baseThree f j) :
    let v := ray ink (pivot f j) (baseThree f j)
    t.run (ray (3*C) (x f*x f-x f*y f j) (baseThree f j)) ⤳
      fork (t.run v) (t.run ((Key.twins.rest t.board).act v)) := by
  intro v
  let B := baseThree f j
  let U := pivot f j
  have low : P ∣ U := by simp (disch := omega) [mod_zero,U,pivot,x,y,zero_pow]
  have eq : ray (3*C) (x f*x f-x f*y f j) B = ray ink (P^(f+f)*(B+U)) B := by
    unfold ray wire B U baseThree pivot y x ink
    congr 1; rw [pow_add]; ring
  rw [eq]
  refine (t.scan unit ink (B+U) _ (by omega)).thenDo ?_
  have see : Sees (ray ink (P*(B+U)) B) ink := by
    simpa using wire_sees 0 ink unit (A := P*(B+U)) (d := 1) rfl (by simpa [B] using low)
  have cut : SameLine ((Pipe.cut ink).act (ray ink (P*(B+U)) B)) v := by
    simpa using cut_wire (q := 0) (s := ink) (d := 1) (B := B) (U := U) rfl
  have left : SameLine ((t.reader.deck.tile .one).act (ray ink (P*(B+U)) B)) v := by
    rw [t.rotate (.inr rfl)]
    exact cut
  have right : SameLine ((t.reader.deck.tile .twins).act (ray ink (P*(B+U)) B))
      ((Key.twins.rest t.board).act v) := by
    change SameLine (((Pipe.cut ink).chain (Key.twins.rest t.board)).act _) _
    rw [Pipe.chain_act]
    exact Pipe.congruent _ cut
  refine ⟨fun n hit => ?_,fun done => done.elim (t.send left) (t.send right)⟩
  obtain ⟨ds,after,no,choices⟩ := pivotWindow unit pf pj
    (by simp (disch := omega) [baseThree,x,y,mod_zero,zero_pow])
  rcases t.options (.cons see cut after) hit with stop|⟨a,ha,m,lt,rest⟩
  · exact False.elim (Bool.false_ne_true (no.symm.trans stop.1))
  have which : a=.one ∨ a=.twins := by
    rcases choices with h|h <;> simp [h] at ha <;> simp [ha]
  rcases which with rfl|rfl
  · exact .inl (Reader.Hit.weaken lt.le (rest.transfer left))
  · exact .inr (Reader.Hit.weaken lt.le (rest.transfer right))

private theorem projections (pf : 0 < f) (pj : 7 ≤ j) :
    t.run (ray (3*C) (x f*x f-x f*y f j) (baseThree f j)) ⤳
      check (f=j) (t.fifths (f+j) (f+j+f)) := by
  have unit : ¬P ∣ baseThree f j := by
    simp (disch := omega) [baseThree, mod_zero, x, y, zero_pow, one_live]
  have split := t.pivotChoice pf (by omega : 0 < j) unit
  refine (split.thenDo ((t.projectThree pf (by omega : 0 < j)).fork
    (t.projectTwo pf pj))).thenDo ?_
  exact ⟨fun _ h => h.elim (fun a => ⟨a.1, .inr a.2⟩) (fun a => ⟨a.1, .inl a.2⟩),
    fun h => h.2.elim (fun a => .inr ⟨h.1,a⟩) (fun a => .inl ⟨h.1,a⟩)⟩

variable {e b : Nat} {m : Int}

theorem compare (pf : 0 < f) (pe : 0 < e) (pb : 0 < b) :
    let L := m*P^e+pulse m f e b
    t.leave (-C) (-9*period b + 9*m*P^e) (period b) f ⤳
      t.run (ray (3*C) L (period b-m*P^e-L)) := by
  intro L
  have unit : ¬P ∣ period b+pulse m f e b := by
    simp (disch := omega) [pulse, period, x, mod_zero, zero_pow, one_live]
  have send : t.leave (-C) (-9*period b + 9*m*P^e) (period b) f ⤳
      t.run (ray G (-pulse m f e b) (period b+pulse m f e b)) := by
    rw [leave, show P^f*(-9*period b+9*m*P^e)= -3*(-pulse m f e b) by unfold pulse x; ring]
    exact t.port (-C) (-3) 0 G (-1) (by decide) (by decide) rfl (by ring)
  have lead := t.one (s := G) (A := -pulse m f e b) pf unit 3 .test
    (by decide) (U := -3*L)
    (by simp (disch := omega) [mod_zero, L, pulse, period, x, zero_pow])
    (by unfold L pulse x; ring)
  exact send.thenDo (lead.thenDo (t.port G (-3) 0 (3*C) (-2) (by decide) (by decide)
    rfl (by unfold L; ring)))

theorem balance (pf : 0 < f) (pe : 0 < e) (pj : 7 ≤ j) :
    t.leave (-C) (-9*period (f+j+e)+9*3*P^e) (period (f+j+e)) f ⤳
      check (f=e) (check (f=j) (t.fifths (f+j) (f+j+e))) := by
  let b := f+j+e
  have pb : 0 < b := by unfold b; omega
  let L := 3*P^e+pulse 3 f e b
  have unit : ¬P ∣ period b-3*P^e-L := by
    simp (disch := omega) [L, pulse, period, x, mod_zero, zero_pow, one_live]
  have pass : t.leave (-C) (-9*period b+9*3*P^e) (period b) f ⤳
      t.run (ray (3*C) L (period b-3*P^e-L)) := t.compare pf pe pb
  by_cases short : e<f
  · rw [failed short.ne']
    exact pass.thenDo (t.falseHalf pe short pj)
  refine pass.thenDo (t.collide pf pe unit (-3) 3 (by decide) (fun h => False.elim (short h))
    (-3*period b+9*P^e) 3 (by unfold L pulse x; ring) ?_ ?_ ?_)
  · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
  · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
  · rintro rfl
    have h : L=x f*x f-x f*y f j := by
      unfold L b pulse period y x
      simp only [pow_add]
      ring
    rw [h, show period b - 3*P^f - (x f*x f-x f*y f j) = baseThree f j by
      unfold baseThree b period y x; simp only [pow_add]; ring]
    exact t.projections pf pj

/-- An attempted split after advancing past the first periodic marker
cannot pay. All three possible leading digits are excluded. -/
theorem overrun (pf : 0 < f) (pe : 0 < e) (pb : 0 < b) :
    t.leave (-C) (-9*period b+9*(-81)*P^e) (period b) f ⤳ dead := by
  let L := -81*P^e+pulse (-81) f e b
  have unit : ¬P ∣ period b- -81*P^e-L := by
    simp (disch := omega) [L, pulse, period, x, mod_zero, zero_pow, one_live]
  have test : t.run (ray (3*C) L (period b- -81*P^e-L)) ⤳ check (f=e) dead := by
    refine t.collide pf pe unit (-3) (-81) (by decide) (fun _ => by decide)
      (-3*period b-243*P^e) (-81) (by unfold L pulse x; ring) ?_ ?_ ?_
    · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
    · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
    · rintro rfl
      refine t.miss pf unit (-84) (by decide) (D := -81-3*period b-243*P^f) ?_ ?_
      · unfold L pulse x; ring
      · simp (disch := omega) [L, pulse, x, period, mod_zero, zero_pow]
        ring
  exact (t.compare pf pe pb).thenDo (test.thenDo ⟨fun _ h => h.2,False.elim⟩)

end Planar.Sieve.Test
