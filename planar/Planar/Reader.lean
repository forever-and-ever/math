import Planar.Blade

/-! # Unrestricted successful words obey the pulse language -/

namespace Planar.Shuttle.Scale
open Mortality Compiler Tape Sieve Calendar
noncomputable section
variable {g : Scale} {z n k : Nat} {v b d : Int} {s : Band}

theorem Primed.relax {m : Nat} {a : Int} (h : g.Primed z n a b) (le : n≤m) :
    g.Primed z m a b := by
  obtain ⟨r,e,run⟩ := h
  exact ⟨r,e,run.relax le⟩

private theorem Run.cycle (den : g.Tone b 1) (head : g.Pulse v d)
    (run : g.Run z n (.read (.cycle s) 1) (g.radix^k*v) b) :
    event g.radix beat (g.active z n) s (↑(k+1 : Nat)) d v b := by
  obtain ⟨r,eq⟩ := head.tone.relative den
  rcases run.seek den head eq with ⟨p,signal,l,lt,tail⟩|⟨j,f,ask,dist,_,l,lt,tail⟩
  · rw [Nat.add_comm] at signal
    obtain ⟨room,⟨i,rule,rfl⟩|⟨rfl,_⟩⟩ := signal
    · refine ⟨by omega,.inl ⟨i,rule,g.radix*r,b,?_,rfl,den,.inl
        ⟨r,rfl,tail.relax lt.le⟩⟩⟩
      rw [show g.radix*r=v-d*b by omega]; push_cast; rfl
    · exact ⟨by omega,.inr (.inr (.inr rfl))⟩
  · unfold span at dist
    rcases ask with ⟨bad,_⟩|⟨bad,_⟩|⟨same,time⟩|⟨low,room,wait⟩
    · contradiction
    · contradiction
    · obtain rfl := Mode.cycle.inj same
      have len : k+1=f := by omega
      rw [len]
      exact (tail.relax lt.le).law den head
    · have high := tail.space den head
      have eq : (↑(k+1 : Nat):Int)-↑(j-(beat+1))=f := by omega
      have tint : (f:Int)%82=(↑(k+1 : Nat)-((↑(j-(beat+1)) : Int)%82))%82 := by
        rw [← eq,Int.sub_emod,Int.sub_emod (↑(k+1 : Nat)) (_%82),Int.emod_emod]
      refine ⟨by omega,.inr (.inl ⟨_,wait,f,by omega,by omega,tint,_,_,?_,rfl,den,
        .inr ⟨rfl,tail.relax lt.le⟩⟩)⟩
      rw [zpow_natCast]; push_cast; rfl

theorem reader (g : Scale) (z n : Nat) : Follows g.radix beat (g.active z n) := by
  intro lane k d x y pk nz small low seen
  obtain ⟨l,rfl⟩ := Int.eq_ofNat_of_zero_le pk.le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
  obtain ⟨i,e⟩ := low
  let u := d+g.radix*i
  have main : x=u := by unfold u; rw [e]; push_cast; rfl
  have pulse : g.Pulse u d := ⟨⟨i,by unfold u; ring⟩,nz,small⟩
  obtain ⟨a,b,val,rfl,den,hit⟩ := seen
  have same : g.radix^(k+1)*u=a := by
    rw [main,zpow_natCast] at val
    exact_mod_cast val
  subst a
  rw [main]
  rcases hit with ⟨r,eq,run⟩|⟨rfl,run⟩
  · rw [pow_succ',mul_assoc] at eq
    rw [← mul_left_cancel₀ g.radix_ne eq] at run
    exact run.cycle den pulse
  · exact run.law den pulse

/-- The pulse certificate returns the exact unscaled echo at the payment gate. -/
theorem Primed.divide {a t : Nat} (dt : Int) (pa : 4*beat<a) (pt : 4*beat<t)
    (kind : (a%82=8 ∧ t%82=4 ∧ dt=1) ∨ (a%82=50 ∧ t%82=44 ∧ dt= -1))
    (run : g.Primed z n (g.radix^a*dt) (g.echo (a+t))) :
    (a=2*t ∨ a=3*t) ∧ g.Run z n (.read (.cycle .pay) 1) (g.radix^(a-1)) (g.echo a) := by
  have line : g.active z n .blade ((g.radix:Rat)^(a:Int)*dt) (1+(g.radix:Rat)^((a:Int)+t)) := by
    refine ⟨_,_,?_,?_,echo_low (by omega),.inr ⟨rfl,run⟩⟩
    · rw [zpow_natCast]; push_cast; rfl
    · rw [echo,← Int.natCast_add,zpow_natCast]; push_cast; rfl
  have nz : (g.radix:Rat)≠0 := by exact_mod_cast g.radix_ne
  have phase := beat_phase
  have high := beat_pos
  have e : ((a:Int)%82=8 ∧ (t:Int)%82=4 ∧ dt=1) ∨
      ((a:Int)%82=50 ∧ (t:Int)%82=44 ∧ dt= -1) := by omega
  obtain ⟨rates,u,b,eq,val,_,⟨r,cost,hit⟩|⟨bad,_⟩⟩ :=
    classify nz (g.reader z n) (by omega) (by omega) (by omega) (by omega) e line
  · rw [zpow_natCast] at eq val
    have den : g.echo a=b := by unfold echo; exact_mod_cast val
    have num : g.radix^a=u := by exact_mod_cast eq
    have power : r=g.radix^(a-1) :=
      mul_left_cancel₀ g.radix_ne (by rw [← cost,← num,g.restored (by omega)])
    rw [power,← den] at hit
    exact ⟨by omega,hit⟩
  · contradiction

end
end Planar.Shuttle.Scale
