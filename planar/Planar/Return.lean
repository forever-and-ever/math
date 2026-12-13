import Planar.Route

/-! # The two return paths -/

namespace Planar.Shuttle.Scale
open Sieve Calendar
noncomputable section
variable {g : Scale} {z m k f t : Nat} {long : Bool}

/-- A register presented for its length test. -/
def Ready (g : Scale) (z m : Nat) :=
  g.Path z .entry (-(g.radix^g.addr m)) (g.echo (g.addr m))

theorem Can.translate (high : 4*beat<k) (tag : k%41=12)
    (tail : g.Path z .entry (-(g.radix^(k+beat))) (g.echo (k+beat))) :
    g.Can z (.read .rise 1) (g.radix^(k-1)*(-1)) (g.echo k) := by
  have home : g.Path z .home (g.radix^(k+beat)) (g.echo (k+beat)) :=
    Path.read (k+beat) ⟨by omega,rfl,rfl⟩ (.inl rfl) (by rw [echo]; ring) tail
  have final : g.AfterReflection z (g.radix^k) (g.echo k+g.radix^(k+beat)) := by
    refine AfterReflection.read (v := 1) k high (.inr (.inl ⟨tag,.inr ⟨rfl,rfl⟩⟩))
      (.inr rfl) (by ring) (u := g.radix^(k+beat)) (by rw [echo]; ring) ?_
    rwa [show g.echo k+g.radix^(k+beat)-g.radix^k=g.echo (k+beat) by rw [echo,echo]; ring]
  have room : span≤k := by have := beat_pos; unfold span; omega
  obtain ⟨u,eq,win⟩ := final
  refine Can.expose (u := -(g.radix^beat*u)) (.inl ⟨rfl,rfl⟩) le_rfl ?_ ?_
  · have line : g.radix^(k-1)=g.radix^2*(g.radix^beat*u) := by
      apply mul_left_cancel₀ g.radix_ne
      rw [g.restored (by omega),eq,← mul_assoc (g.radix^2),← pow_add,← mul_assoc,← pow_succ',
        show 2+beat+1=span by unfold span; omega]
    rw [line,show 1-1+2=2 by decide]; ring
  rw [neg_neg,show g.echo k-g.radix^span* -(g.radix^beat*u)=g.echo k+g.radix^(k+beat) by
    rw [pow_add,eq]; ring]
  have ask : Delay .after (2*beat+1) := .inr (.inl ⟨rfl,rfl⟩)
  refine Can.expose ask (by have := beat_pos; unfold span; omega) (u := u) ?_ ?_
  · rw [show 2*beat+1-span+2=beat by have := beat_pos; unfold span; omega]
  · rwa [← eq]

theorem Path.load (high : 4*beat<t) (tag : t%41=12)
    (win : g.Path z .entry (-(g.radix^t)) (g.echo t)) :
    g.Path z (.cycle .reflection) (-(g.radix^t)) 1 :=
  reflectAndRead t high (.inr (.inl ⟨tag,.inl ⟨rfl,rfl⟩⟩)) (.inl rfl)
    (v := -1) (by ring) (by rw [echo]; ring) (by rw [echo]; ring) win

theorem Path.strip (high : 4*beat<t) (tag : t%41=12) (room : 4*beat<f) (clock : Timer f)
    (win : g.Path z .entry (-(g.radix^t)) (g.echo t)) :
    g.AfterReflection z (g.radix^f) (g.echo (t+f)) := by
  have exit (d : Int) : Exit f d (.read (.cycle .reflection) 1) := .inr (.inr ⟨clock,rfl⟩)
  have next : g.Path z (.cycle .reflection) (g.radix^(t+f)-g.radix^f) (g.echo (t+f)-g.radix^f) :=
    reflectAndRead f room (exit 1) (.inl rfl) (v := -1+g.radix^t) (by rw [pow_add]; ring)
      (by rw [echo]; ring) (by ring) (load high tag win)
  exact AfterReflection.read f room (exit (-1)) (.inr rfl) (v := 1) (by ring) (by rw [echo]; ring) next

theorem Path.pay {a : Nat} (paid : a=g.addr m+fee long) (high : g.floor<a)
    (win : g.Ready z m) : g.Path z (.cycle .pay) (g.radix^a) (g.echo a) := by
  subst a
  have big := g.deep m
  have h : 4*beat<g.addr m+fee long := by omega
  refine read _ ⟨h,.inr ⟨rfl,rfl,high,rfl⟩⟩ (.inl rfl) (u := -(g.radix^(g.addr m+fee long)))
    (by rw [echo]; ring) ?_
  refine read _ ⟨h,rfl,rfl⟩ (.inr rfl) (u := g.radix^(g.addr m+fee long))
    (by rw [echo]; ring) ?_
  exact delayed _ ⟨big,g.addr_tag _⟩ (by rw [pow_add])
    (strip big (g.addr_tag _) (fee_bounds _).1 (timer _) win)

end
end Planar.Shuttle.Scale
