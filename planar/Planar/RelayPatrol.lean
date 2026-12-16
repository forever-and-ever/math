import Planar.RelayLeaves

/-!
# From local trees to the unrestricted comparison cover

No assumption is made that a proposed pulse has the correct sign,
address or even the correct magnitude. Use the zero tree strictly
before arrival and the tree for the actual leading coefficient on
the final tick.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {g : Scale} {target n k : ℕ} {s : Cursor} {d : ℤ} {u v : ℚ}
  {table : List Docket} {a : Docket} {x z : Beam}

private theorem soften {pause gate : ℚ → Prop} {w : ℚ}
    (p : Cover m.dial m.place m.radius m.ink pause gate true w) :
    Cover m.dial m.place m.radius m.ink pause gate false w := by
  cases p with
  | ones back tail => exact .ones back tail
  | field cap back tail => exact .field cap back tail
  | pair bits back tail => exact .pair bits back tail
  | choose back dark fire => exact .choose back dark fire
  | start cap back tail => exact .start cap back tail
  | frame cap back tail => exact .frame cap back tail
  | endAt cap back eq here => exact .endAt cap back eq here

private theorem continued (step : ContinueAt m g target table a d x) (ne : d ≠ 0)
    (served : Serves g target a s n) :
    Inside (positions m g target table) g s (n+1) d (d+m.Z*u) (x.eval u) := by
  obtain ⟨b,mem,⟨y,port,rfl⟩,route⟩ := step
  obtain ⟨_,turn,hit,fresh⟩ := route.resolve_left (fun h => ne h.1)
  rw [served.1] at hit
  refine ⟨b.cursor,turn,(stamp.strike (stamp.next served.2)).mp hit,?_⟩
  rw [positions,if_neg turn]
  exact ⟨b,mem,fresh,y,port,by rw [Beam.after_eval,add_sub_cancel_left]⟩

private theorem landing (step : GateAt m g target a d z)
    (served : Serves g target a s n) :
    AtGate m g target s (n+1) d (d+m.Z*u) (z.eval u) := by
  have eq := stamp.next served.2
  rcases step with ⟨e,later,ord,rfl⟩ | ⟨start,hit,rfl,rfl⟩
  · rw [served.1] at ord
    exact .inl ⟨_,le_rfl,e,later,stamp.order eq ord,by
      rw [Beam.turn_eval,Nat.sub_self,pow_zero,one_mul]⟩
  · exact .inr ⟨served.1.symm.trans start,(stamp.hit eq).mp hit,rfl,Beam.last_eval ..⟩

private theorem premature (step : GateAt m g target a 0 z)
    (served : Serves g target a s n) :
    AtGate m g target s (n+(k+1+1)) d v (z.eval (m.Z^k*v)) := by
  obtain ⟨e,later,ord,rfl⟩ := step.resolve_right (fun h => (by decide : (0:ℤ) ≠ -1) h.2.2.1)
  rw [served.1] at ord
  refine .inl ⟨n+1,by omega,e,later,stamp.order (stamp.next served.2) ord,?_⟩
  rw [Beam.turn_eval,Int.cast_zero,zero_add,
    show n+(k+1+1)-(n+1) = k+1 by omega,pow_succ',mul_assoc]

private theorem dormant (small : |d| < 100) (bound : Meter m.place 1000000 u) (k : ℕ) :
    Meter m.place 1000000 (m.Z^k*(d+m.Z*u)) := by
  have tiny : Meter m.place (1/1000000) m.Z :=
    ⟨m.tick.localAt ▸ m.clock.mem,m.tick.rapid⟩
  have cap : Meter m.place 100 (d : ℚ) :=
    ⟨m.place.cast d,by exact_mod_cast small.le⟩
  have unit := tiny.relax (show (1:ℚ)/1000000 ≤ 1 by norm_num)
  exact ((cap.add (tiny.mul bound)).relax (by norm_num)).damp (unit.power k)

namespace Patrol

variable (p : Patrol m g target table)
include p

theorem interval (ne : d ≠ 0) (small : |d| < 100) (bound : Meter m.place 1000000 u)
    (k : ℕ) (mem : a ∈ table) (port : x ∈ a.ports) (served : Serves g target a s n) :
    Cover m.dial m.place m.radius m.ink
      (Inside (positions m g target table) g s (n+(k+1)) d (d+m.Z*u))
      (AtGate m g target s (n+(k+1)) d (d+m.Z*u)) true
      (x.eval (m.Z^(k+1)*(d+m.Z*u))) := by
  induction k generalizing a x n with
  | zero =>
    rw [pow_one,← Beam.before_eval]
    exact (p.panels a mem x port d small).splice bound
      (fun _ h => .stop (continued h ne served)) (fun _ h => landing h served)
  | succ k ih =>
    have tree := p.panels a mem x port 0 (by decide)
    have eq := Beam.before_eval m 0 x (m.Z^k*(d+m.Z*u))
    rw [Int.cast_zero,zero_add,← mul_assoc m.Z (m.Z^k),← pow_succ',← mul_assoc,
      ← pow_succ'] at eq
    rw [← eq]
    refine tree.splice (dormant small bound k) ?_ (fun _ h => premature h served)
    rintro _ ⟨b,mem',⟨y,port',rfl⟩,route⟩
    have next := (route.resolve_right (fun h => h.1 rfl)).2.pass (stamp.next served.2)
    rw [served.1] at next
    rw [Beam.after_eval,← mul_assoc,← pow_succ',show n+(k+1+1) = n+1+(k+1) by omega]
    exact soften (ih mem' port' next)

/-- Every table satisfying the local checks supplies the entire
soundness side of the layout interface. -/
theorem layout : Layout m g target (positions m g target table) where
  fresh _ _ := by simp [positions]
  launch := by
    have empty : Meter m.place 1000000 0 := Meter.zero.relax (by norm_num)
    have step := p.launch.splice (pause := fun _ => False)
      (hit := fun z => z = -m.Z^(seed g)) empty (fun _ bad => bad.elim)
      (fun z h => h.symm ▸ Beam.fixed_eval _ _)
    rwa [Beam.fixed_eval] at step
  cover := by
    intro s k d u w pos ne small bound seen
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    have locate : ∃ a ∈ table, Serves g target a s 0 ∧
        ∃ x ∈ a.ports, w = x.eval (m.Z^(k+1)*(d+m.Z*u)) := by
      unfold positions at seen
      split at seen
      next eq =>
        subst s
        exact ⟨_,p.opening,root_serves ..,_,List.mem_singleton_self _,seen.trans
          (Beam.source_eval ..).symm⟩
      next => exact seen
    obtain ⟨_,mem,served,_,port,rfl⟩ := locate
    simpa only [zero_add] using p.interval ne small bound k mem port served

end Patrol
end Planar.Relay
