import Planar.RelayQuarry

/-!
# Finite and unrestricted local certificates

For a prime numerator, the two finite tables are equivalent to a
one-tick simulation with finitely many slopes and arbitrary constant
terms, and exact payments on all admissible phrases. This does not
assume that just any proof of soundness can be cut at tick boundaries.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {g : Scale} {target n : ℕ} {s : Cursor}
  {d : ℤ} {a : Docket} {table : List Docket} {x z : Beam}

theorem GateAt.retime (h : GateAt m g target a d z) (serves : Serves g target a s n)
    (x : Beam) : GateAt m g target (singleton s n x) d z := by
  have eq := stamp.next serves.2
  rcases h with ⟨e,b,ord,rfl⟩|⟨start,hit,rfl,rfl⟩
  · rw [serves.1] at ord
    exact .inl ⟨e,b,stamp.order eq ord,rfl⟩
  · exact .inr ⟨serves.1.symm.trans start,(stamp.hit eq).mp hit,rfl,rfl⟩

/-- All exact times represented by rows of a finite table. -/
def unroll (table : List Docket) (g : Scale) (target : ℕ) : Watch :=
  fun s n x => ∃ a ∈ table, Serves g target a s n ∧ x ∈ a.ports

theorem Patrol.guards (p : Patrol m g target table) :
    Guards m g target (unroll table g target) := by
  refine ⟨⟨_,p.opening,root_serves ..,List.mem_singleton_self _⟩,?_,p.launch,?_⟩
  · have pool := (table.flatMap Docket.ports).finite_toSet.image Beam.rate
    refine pool.subset ?_
    rintro _ ⟨_,_,b,⟨i,mem,_,atPort⟩,rfl⟩
    exact ⟨b,List.mem_flatMap.mpr ⟨i,mem,atPort⟩,rfl⟩
  · rintro t k b ⟨i,mem,here,port⟩ e he
    refine (p.panels i mem b port e he).lift ?_ (fun _ h => h.retime here b)
    rintro _ ⟨j,page,⟨y,yes,rfl⟩,step⟩
    rcases step with ⟨rfl,next⟩|⟨ne,diff,hit,next⟩
    · rw [here.1] at next
      exact ⟨t,k+1,y,.inl ⟨rfl,rfl,rfl⟩,
        ⟨j,page,next.pass (stamp.next here.2),yes⟩,rfl⟩
    · rw [here.1] at hit
      exact ⟨j.cursor,0,y,.inr ⟨ne,diff,(stamp.strike (stamp.next here.2)).mp hit,rfl⟩,
        ⟨j,page,next,yes⟩,rfl⟩

theorem Drawing.Built.vacuum {a : Drawing} {B : ℕ} (h : a.Built B m) : Nonempty (Vacuum m) := by
  obtain ⟨p,N,hp,eq,ring⟩ := h.localAt
  exact ⟨Vacuum.fromPrime (p := p) (N := N) m eq ring⟩

/-- Exact finite reduction of the two local proof obligations. -/
theorem local_iff (m : Rig) (g : Scale) (v : Vacuum m) (pos : 0 < target) :
    ((∃ w, Guards m g target w) ∧ Casting m g target) ↔
    ∃ a b, Patrol m g target a ∧ Funding m g target b := by
  constructor
  · rintro ⟨⟨w,p⟩,c⟩
    obtain ⟨a,r⟩ := p.patrol v
    obtain ⟨b,f⟩ := c.table
    exact ⟨a,b,r,f⟩
  · rintro ⟨_,_,p,f⟩
    exact ⟨⟨_,p.guards⟩,f.casting pos⟩

end Planar.Relay
