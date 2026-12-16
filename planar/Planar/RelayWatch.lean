import Planar.RelayDebit

/-!
# One-tick simulation before the finiteness argument

There need not be any a priori bound on the number of cut points
or their rational constant terms. Only the possible multipliers of
the outstanding data must form a finite set.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

/-- Arbitrary physical positions, with the exact elapsed time. -/
abbrev Watch := Cursor → ℕ → Beam → Prop

/-- The control effect of one tick that does not end at a gate. -/
def March (g : Scale) (s : Cursor) (n : ℕ) (d : ℤ) (t : Cursor) (j : ℕ) :=
  (d = 0 ∧ t = s ∧ j = n+1) ∨
    (d ≠ 0 ∧ t ≠ .band .reflection ∧ Strike g s (n+1) d t ∧ j = 0)

/-- A single position immediately before a tick. No inset is needed
in the soundness checks. -/
def singleton (s : Cursor) (n : ℕ) (x : Beam) : Docket := ⟨s,n,0,[x]⟩

/-- The residual coordinate at an uncompressed successor. -/
def Ahead (m : Rig) (g : Scale) (w : Watch) (s : Cursor) (n : ℕ) (d : ℤ) (y : Beam) :=
  ∃ t j x, March g s n d t j ∧ w t j x ∧ y = Beam.after m x

/-- An uncompressed local simulation. -/
structure Guards (m : Rig) (g : Scale) (target : ℕ) (w : Watch) : Prop where
  start : w (.band .reflection) 0 (Beam.source m)
  slopes : {r | ∃ s n x, w s n x ∧ x.rate = r}.Finite
  launch : Panel m (fun _ => False) (fun z => z = Beam.fixed (-m.Z^(seed g))) true
    (Beam.fixed (ReturnHinge.input m.dial (1+m.dial.edge)))
  step : ∀ {s n x}, w s n x → ∀ d : ℤ, |d| < 100 →
    Panel m (Ahead m g w s n d) (GateAt m g target (singleton s n x) d) true
      (Beam.before m d x)

variable {m : Rig} {g : Scale} {target n : ℕ} {s : Cursor}
  {w : Watch} {x : Beam} {h : ℤ}

/-- A panel can enlarge either of its two sets of permitted exits. -/
theorem Panel.lift {l r l' r' : Beam → Prop} {strict : Bool} (p : Panel m l r strict x)
    (pass : ∀ y, l y → l' y) (exit : ∀ z, r z → r' z) : Panel m l' r' strict x := by
  induction p with
  | stop here => exact .stop (pass _ here)
  | ones back _ ih => exact .ones back ih
  | field cap back _ ih => exact .field cap back ih
  | pair bits back _ ih => exact .pair bits back ih
  | choose back _ _ dark fire => exact .choose back dark fire
  | start cap back _ ih => exact .start cap back ih
  | frame cap back _ ih => exact .frame cap back ih
  | endAt cap back balance here => exact .endAt cap back balance (exit _ here)

/-- A common denominator for a single step of every kind. -/
structure Tariff (m : Rig) (w : Watch) (h : ℤ) : Prop where
  ne : h ≠ 0
  origin : Lattice.Clears h m.dial.base
  ink : Lattice.Clears h m.ink
  slope : ∀ {s n x}, w s n x → Lattice.Clears h (x.rate*m.Z)

/-- The part of a simulation on the fixed lattice. -/
def Trimmed (w : Watch) (h : ℤ) : Watch :=
  fun s n x => w s n x ∧ Within s ∧ Lattice.Clears h x.bias

namespace Guards

variable (p : Guards m g target w)
include p

theorem bound (ok : w s n x) : Meter m.place (2*m.radius) x.bias := by
  have cap := (p.step ok 0 (by decide)).bound
  simpa only [Beam.before,Beam.apply,Beam.eval,Int.cast_zero,mul_zero,add_zero] using cap

theorem tariff : ∃ h, Tariff m w h := by
  have set := ((p.slopes.image (· * m.Z)).insert m.ink).insert m.dial.base
  obtain ⟨h,ne,pay⟩ := Lattice.common set
  refine ⟨h,ne,pay _ (Set.mem_insert ..),pay _ (Set.mem_insert_of_mem _ (Set.mem_insert ..)),?_⟩
  intro s n x ok
  exact pay _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_image_of_mem _ ⟨s,n,x,ok,rfl⟩)))

theorem trim (v : Vacuum m) (cost : Tariff m w h) :
    Guards m g target (Trimmed w h) := by
  refine ⟨⟨p.start,trivial,cost.origin⟩,p.slopes.subset ?_,p.launch,?_⟩
  · rintro _ ⟨s,n,x,ok,rfl⟩
    exact ⟨s,n,x,ok.1,rfl⟩
  · rintro s n x ⟨ok,small,price⟩ d hd
    have add : Lattice.Clears h (x.rate*(m.Z*d)) := by
      obtain ⟨b,eq⟩ := cost.slope ok
      exact ⟨b*d,by rw [Int.cast_mul,← eq]; ring⟩
    have paid : v.Credit (Beam.before m d x).bias h := (v.fixed price).add add
    refine ((p.step ok d hd).debit cost.ink paid).lift ?_ (fun _ t => t)
    rintro _ ⟨⟨t,j,y,move,seen,rfl⟩,debited⟩
    have title : v.Credit y.bias h := by
      simpa only [Beam.after,Beam.apply,Beam.eval,mul_zero,add_zero] using debited
    have seated : Within t := by
      rcases move with ⟨_,rfl,_⟩|⟨_,_,strike,_⟩
      · exact small
      · exact strike.seated
    exact ⟨t,j,y,move,⟨seen,seated,v.cancel title (p.bound seen).mem⟩,rfl⟩

end Guards
end Planar.Relay
