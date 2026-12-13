import Planar.Knife

/-!
# Every successful arithmetic word meets the pulse language

At the end of a pulse, the physical numerator has already been
divided by one radix. The certificate instead uses the numerator
at the pulse position and accounts for any pending shear immediately.
The budget is carried along unchanged as an upper bound.
-/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section

/-- Signals admitting a physical continuation, in certificate coordinates. -/
def active (g : Scale) (z n : Nat) : Calendar.Live := fun s x y =>
  ∃ r b : Int, x=↑(g.radix*r) ∧ y=↑(if s.shear then b-g.radix*r else b) ∧
    g.Tone b 1 ∧ g.Run z n (resume s) r b

variable {g : Scale} {z n k i : Nat} {v b d : Int} {s : Band}

private theorem Run.receipt (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.read (.issue true) 1) (g.radix^k*v) b) : (k+1)%7=2 := by
  obtain ⟨_,eq⟩ := pulse.tone.relative den
  rcases run.seek (by decide) den pulse eq with ⟨_,⟨_,test,_⟩,_⟩|⟨_,_,ask,_⟩
  · rw [Nat.add_comm]
    exact (test.2 rfl).2
  · simp [Delay] at ask

private theorem Run.cycle (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (.read (.cycle s) i) (g.radix^k*v) b) :
    event g.radix (g.active z n) s (i+k) d v b := by
  obtain ⟨r,eq⟩ := pulse.tone.relative den
  rcases run.seek (by simp) den pulse eq with ⟨p,sig,l,lt,tail⟩|⟨t,f,ask,dist,l,lt,tail⟩
  · obtain ⟨high,⟨j,edge,rfl⟩|⟨rfl,clock,_⟩⟩ := sig
    · refine ⟨fun h => by have := high h; omega,.inl ⟨j,?_,r,b,?_,?_,den,tail.relax lt.le⟩⟩
      · simpa only [Int.natCast_add] using edge
      · rw [show g.radix*r=v-d*b by omega]
        push_cast; rfl
      · split
        · rw [show g.radix*r=v-d*b by omega]; push_cast; rfl
        · rfl
    · have phase : (i+k)%7=4 := by
        rcases clock with eq|eq <;> rw [eq,timer_phase]
      exact ⟨fun _ => by have := high rfl; omega,.inr (.inr (.inr ⟨rfl,by omega⟩))⟩
  · obtain ⟨room,wait,phase⟩ := ask
    have high := tail.space den pulse
    refine ⟨fun h => by subst s; contradiction,.inr (.inl ⟨wait,
      ((f+1 : Nat) : Int),by omega,by omega,by omega,_,_,?_,?_,den,tail.relax lt.le⟩)⟩
    · rw [zpow_natCast,pow_succ']
      push_cast; ring
    · simp only [Band.shear,beq_self_eq_true,Bool.true_or,if_true,zpow_natCast]
      push_cast; ring

private theorem Run.event (den : g.Tone b 1) (pulse : g.Pulse v d)
    (run : g.Run z n (resume s) (g.radix^k*v) b) :
    event g.radix (g.active z n) s ((k:Int)+1) d v
      ↑(if s.shear then b-g.radix*(g.radix^k*v) else b) := by
  cases s with
  | split =>
    obtain ⟨t,eq,l,lt,tail⟩ := run.split den pulse
    have more := (tail.relax lt.le).cycle (den.minus v (Nat.succ_pos k)) pulse
    have dist : ((3 : Nat):Int)+t=k+1 := by omega
    rw [dist,Nat.succ_eq_add_one,pow_succ',mul_assoc] at more
    exact more
  | pay =>
    have phase := run.receipt den pulse
    exact ⟨by simp,.inr (.inr (.inl ⟨rfl,by omega⟩))⟩
  | either | later | one | three =>
    rw [add_comm (k:Int)]
    exact run.cycle den pulse

theorem reader (g : Scale) (z n : Nat) : Follows g.radix (g.active z n) := by
  intro lane k d x y pk nz small low seen
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le pk.le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
  obtain ⟨i,e⟩ := low
  let u := d+g.radix*i
  have main : x=u := by unfold u; rw [e]; push_cast; rfl
  have pulse : g.Pulse u d := ⟨⟨i,by unfold u; ring⟩,nz,small⟩
  obtain ⟨r,b,val,rfl,den,hit⟩ := seen
  have same : g.radix^k*u=r := by
    rw [main,zpow_natCast] at val
    have e' : g.radix^(k+1)*u=g.radix*r := by exact_mod_cast val
    rw [pow_succ',mul_assoc] at e'
    exact mul_left_cancel₀ g.radix_ne e'
  subst r
  rw [main,Nat.cast_succ]
  exact hit.event den pulse

end
end Planar.Shuttle.Scale
