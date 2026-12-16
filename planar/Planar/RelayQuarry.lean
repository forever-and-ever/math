import Planar.RelayWatch

/-!
# A finite patrol extracted from an arbitrary simulation

Restrict to a fixed lattice using the first-step bound. A time stamp,
a bounded cursor, a slope and a point of that lattice suffice to
identify the next local proof. Keep one row for each inhabited key.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Guards
variable {m : Rig} {g : Scale} {target : ℕ} {w : Watch} {h : ℤ}

private abbrev Entry (w : Watch) := {p : Cursor × ℕ × Beam // w p.1 p.2.1 p.2.2}

private theorem rack (p : Guards m g target w) (cost : Tariff m w h) :
    ∃ l : List Docket,
      (∀ a ∈ l, ∃ s n x, a = singleton s n x ∧ Trimmed w h s n x) ∧
      ∀ s n x, Trimmed w h s n x → ∃ a ∈ l, Serves g target a s n ∧ x ∈ a.ports := by
  let A := {b : ℚ | Lattice.Clears h b ∧ |b| ≤ 2*m.radius}
  let R := {r | ∃ s n x, w s n x ∧ x.rate = r}
  letI : Finite A := Lattice.bounded cost.ne _
  letI : Finite R := p.slopes
  let key (a : Entry (Trimmed w h)) :=
    let s := a.val.1
    let n := a.val.2.1
    let x := a.val.2.2
    let ok := a.property
    ((⟨s,ok.2.1⟩ : Seat),stamp g target n,
      (⟨x.bias,ok.2.2,(p.bound ok.1).size⟩ : A),(⟨x.rate,s,n,x,ok.1,rfl⟩ : R))
  let row (a : Entry (Trimmed w h)) := singleton a.val.1 a.val.2.1 a.val.2.2
  obtain ⟨l,all⟩ := Purse.thin key
  refine ⟨l.map row,?_,?_⟩
  · intro a mem
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,_,_,rfl,b.property⟩
  · intro s n x ok
    obtain ⟨b,mem,eq⟩ := all ⟨(s,n,x),ok⟩
    have first := Prod.mk.inj eq
    have second := Prod.mk.inj first.2
    have last := Prod.mk.inj second.2
    have same : b.val.2.2 = x := by
      apply Beam.ext_eval
      intro u
      have bias : b.val.2.2.bias = x.bias := congrArg Subtype.val last.1
      have rate : b.val.2.2.rate = x.rate := congrArg Subtype.val last.2
      rw [Beam.eval,Beam.eval,bias,rate]
    exact ⟨row b,List.mem_map_of_mem mem,
      ⟨congrArg Subtype.val first.1,second.1⟩,List.mem_singleton.mpr same.symm⟩

private theorem patrol_of_rows (p : Guards m g target w) {l : List Docket}
    (valid : ∀ a ∈ l, ∃ s n x, a = singleton s n x ∧ w s n x)
    (save : ∀ s n x, w s n x → ∃ a ∈ l, Serves g target a s n ∧ x ∈ a.ports) :
    Patrol m g target (root m::l) := by
  have full : ∀ a ∈ root m::l, ∃ s n x, a = singleton s n x ∧ w s n x := by
    intro a h
    rcases List.mem_cons.mp h with rfl|mem
    · exact ⟨_,_,_,rfl,p.start⟩
    · exact valid _ mem
  refine ⟨List.mem_cons_self,p.launch,?_⟩
  intro a mem x port d hd
  obtain ⟨s,n,y,rfl,ok⟩ := full _ mem
  obtain rfl : x = y := List.mem_singleton.mp port
  refine (p.step ok d hd).lift ?_ (fun _ h => h)
  rintro _ ⟨t,j,z,step,seen,rfl⟩
  obtain ⟨b,inTable,here,found⟩ := save _ _ _ seen
  refine ⟨b,List.mem_cons_of_mem _ inTable,⟨z,found,rfl⟩,?_⟩
  rcases step with ⟨rfl,rfl,rfl⟩|⟨ne,away,hit,rfl⟩
  · exact .inl ⟨rfl,here⟩
  · rw [← here.1] at away hit
    exact .inr ⟨ne,away,hit,rfl,here.2⟩

theorem patrol (p : Guards m g target w) (v : Vacuum m) :
    ∃ l, Patrol m g target l := by
  obtain ⟨_,cost⟩ := p.tariff
  obtain ⟨l,valid,save⟩ := rack p cost
  exact ⟨_,patrol_of_rows (p.trim v cost) valid save⟩

end Guards
end Planar.Relay
