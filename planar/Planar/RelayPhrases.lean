import Planar.RelayPhysical

/-!
# Spelling a successful pulse path

Cut only at a reflection. Each resulting finite phrase is paid for
by one exact balance. The final negative cursor needs a stop request,
then a separate adjusted finish one frame after the pulse.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- Length in ticks and total predicted value, with all placements
measured from the beginning of this suffix of a segment. -/
inductive Phrase (g : Scale) (c : Clock) (target : ℕ) : Cursor → ℕ → ℚ → Prop where
  | last {s j e later} (ord : Order g target s j e later) :
      Phrase g c target s j (c.Z^j*(e+forecast c later))
  | read {s t j d k v} (hit : Strike g s j d t) (ne : t ≠ .band .reflection)
      (tail : Phrase g c target t k v) :
      Phrase g c target s (j+k) (c.Z^j*(d+v))

/-- Obligations on legal plans only, with no hypothesis on illicit words. -/
structure Casting (m : Rig) (g : Scale) (target : ℕ) : Prop where
  /-- Launch also forecasts a positive pulse beyond its last frame. -/
  launch : ∃ k, Balance m.dial (2*m.plate.frame*k)
    (1+m.dial.edge+m.Z^(k+seed g))
  /-- Regular and short plans. -/
  plans : ∀ {k v}, Phrase g m.clock target (.band .reflection) k v →
    Balance m.dial (2*m.plate.frame*k) v
  /-- Odd number of frames, with the adjustment exactly at the end. -/
  finish : let endAt := 2*m.plate.frame*target + m.plate.frame
    Balance m.dial endAt (-m.Z^target-m.r^endAt*(1-m.dial.edge))

/-- A final residual whose gate has a spelling. -/
def Release (m : Rig) (z : ℚ) := ∃ n, Exit m.dial m.place n z

/-- A segment waiting for its earlier pulses to be prepended. -/
def Pending (m : Rig) (g : Scale) (target : ℕ) (s : Cursor) (u : ℚ) :=
  ∃ k v z, Phrase g m.clock target s k v ∧
    orient s u = v+m.Z^k*z ∧ Release m z

variable {m : Rig} {g : Scale} {target n k : ℕ} {s t : Cursor} {d : ℤ}
  {x y a b u v : ℚ}

theorem Pending.live (h : Pending m g target (.band .reflection) u) (cast : Casting m g target) :
    Live m.dial m.place (fresh m.dial (ReturnHinge.flip u)) := by
  obtain ⟨k,_,_,plan,eq,_,out⟩ := h
  refine (cast.plans plan).realize m.fit out ?_
  rw [show (m.q^7)^(2*m.plate.frame*k) = m.Z^k from m.period k]
  exact eq

theorem Pending.release (h : Pending m g target (.band .reflection) (x/y))
    (cast : Casting m g target) (low : Minor m.clock x 0) (den : Minor m.clock y 1) :
    Release m (x/y) := by
  have front : Reads m.place 1 x 0 := by simpa using m.tick.low low
  have back : Reads m.place 1 y 1 := by simpa using m.tick.low den
  have small := (front.div back le_rfl one_ne_zero (by simp)).alter (div_one _)
  obtain ⟨n,run⟩ := h.live cast
  exact ⟨n+1,.inr ⟨small,n,Nat.lt_succ_self _,run⟩⟩

private theorem orient_ratio {c : Clock} (s : Cursor) (low : Minor c a 0) (den : Minor c b 1) :
    orient s (a/b) = (face s a b).1/(face s a b).2 := by
  by_cases eq : s = .band .reflection
  · subst s
    change ReturnHinge.flip (a/b) = -a/(b-a)
    have nz := low_ne den
    have gap := low_ne (low_less den low)
    have diff := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp gap))
    rw [ReturnHinge.flip]
    field_simp
    ring
  · rw [orient_direct eq,face_direct eq]

theorem Pending.prepend (h : Pending m g target t (x/y)) (cast : Casting m g target)
    (hit : Strike g s k d t) (low : Minor m.clock x 0) (den : Minor m.clock y 1)
    (eq : orient s u = m.Z^k*(d+x/y)) : Pending m g target s u := by
  by_cases turn : t = .band .reflection
  · subst t
    refine ⟨_,_,_,.last (.dot hit),?_,h.release cast low den⟩
    rw [eq]
    simp only [forecast,Bool.false_eq_true,if_false,add_zero]
    rw [mul_add]
  · obtain ⟨j,v,z,score,line,out⟩ := h
    refine ⟨_,_,z,.read hit turn score,?_,out⟩
    have cut := (orient_direct turn _).symm.trans line
    rw [eq,cut,pow_add]
    ring

theorem Casting.stop (p : Casting m g target) (pos : 0 < target) :
    Pending m g target (.negative 0) (-m.clock.Z^target/m.clock.echo target) := by
  have unit := m.clock.echo_low pos
  have nz := low_ne unit
  have small : Reads m.place 1 (m.Z^target) 0 := by
    simpa using m.tick.low ((Price.one (c := m.clock)).distant pos)
  have den : Reads m.place 1 (m.clock.echo target) 1 := by simpa using m.tick.low unit
  have low := (small.div den le_rfl one_ne_zero (by simp)).alter (div_one _)
  have term : Exit m.dial m.place 0 (1-m.dial.edge) := .inl rfl
  have last : Live m.dial m.place (fresh m.dial (-m.Z^target)) :=
    p.finish.realize m.fit term (by rw [sub_add_cancel])
  have turn : ReturnHinge.flip (m.Z^target/m.clock.echo target) = -m.Z^target := by
    have diff : m.Z^target-m.clock.echo target ≠ 0 := by simp [Clock.echo,Rig.Z]
    rw [ReturnHinge.flip]
    field_simp
    rw [Clock.echo,Rig.Z]
    ring
  obtain ⟨n,run⟩ := last
  refine ⟨_,_,_,.last .stop,?_,n+1,.inr ⟨low,n,Nat.lt_succ_self _,?_⟩⟩
  · simp only [orient,Int.cast_neg,Int.cast_one,forecast,Bool.false_eq_true,if_false,add_zero]
    field_simp
    rw [Clock.echo]
    ring
  · change m.dial.Trail m.place n (fresh m.dial
      (ReturnHinge.flip (m.Z^target/m.clock.echo target)))
    rw [turn]
    exact run

theorem Track.pending (path : Track g m.clock target s n a b)
    (cast : Casting m g target) (pos : 0 < target) : Pending m g target s (a/b) := by
  induction path with
  | stop => exact cast.stop pos
  | @pulse s k d t n x y a b hit eq tail ih =>
    obtain ⟨low,den⟩ := tail.low pos
    obtain ⟨num,back⟩ := (Track.pulse hit eq tail).low pos
    refine ih.prepend cast hit low den ?_
    rw [orient_ratio s num back,eq]
    change m.Z^k*(d*y+x)/y = _
    rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ (low_ne den)]
  | @wait s k n x y a b pause eq tail ih =>
    obtain ⟨low,den⟩ := tail.low pos
    obtain ⟨num,back⟩ := (Track.wait pause eq tail).low pos
    refine ⟨_,_,_,.last (.wait pause),?_,ih.release cast low den⟩
    rw [orient_ratio s num back,eq]
    simp [forecast,mul_div_assoc,Rig.Z]
  | @rise k n x y valid tail ih =>
    obtain ⟨low,den⟩ := tail.low pos
    refine ⟨_,_,_,.last (.rise valid),?_,ih.release cast low den⟩
    simp only [orient,forecast,if_true,Int.cast_zero,zero_add,Rig.Z]
    rw [mul_div_assoc,add_div,mul_div_cancel_right₀ _ (low_ne den),mul_add]

theorem Casting.dead (p : Casting m g target) {i : ℕ} (eq : target = g.addr (g.input i))
    (halt : Mortality.SourceMachine.U2Halts i) : m.dead := by
  subst target
  have valid : Eligible g (g.addr (g.input i)) :=
    .inr ⟨g.input i,rfl,stepSize_pos.trans (g.opened i).1,(g.opened i).2.1⟩
  have pos := (Nat.zero_le _).trans_lt valid.high
  obtain ⟨_,run⟩ := sing g m.clock i halt
  have plan := run.pending p pos
  obtain ⟨low,den⟩ := run.low pos
  obtain ⟨n,out⟩ := plan.release p low den
  obtain ⟨k,enter⟩ := p.launch
  refine m.launch.mpr (enter.realize m.fit out ?_)
  rw [show (m.q^7)^(2*m.plate.frame*k) = m.Z^k from m.period k,pow_add,div_one,Rig.Z]
  ring

/-- Reduction for every plate with both layout certificates. -/
theorem physical {i : ℕ} {sites : Sites} (look : Layout m g (g.addr (g.input i)) sites)
    (cast : Casting m g (g.addr (g.input i))) :
    m.dead ↔ Mortality.SourceMachine.U2Halts i :=
  ⟨look.halts rfl,cast.dead rfl⟩

end Planar.Relay
