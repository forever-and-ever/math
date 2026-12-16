import Planar.RelaySites

/-! # Resolving a gate at or before the first mismatch -/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

variable {m : Rig} {a : Sites} {g : Scale} {target n k j : ℕ}
  {s : Cursor} {d e : ℤ} {later : Bool} {v b : ℚ}

theorem Order.digit (o : Order g target s j e later) : e = 0 ∨ e = 1 ∨ e = -1 := by
  cases o with
  | dot hit => exact .inr hit.1
  | wait | rise | stop => omega

private theorem cost {c : Clock} (den : Price c b 4800) (digit : e = 0 ∨ e = 1 ∨ e = -1) :
    Price c (e*b) 4800 ∧ Price c (forecast c later*b) 4800 := by
  have zero := (Price.zero (c := c)).weaken (show (0:ℤ) ≤ 4800 by decide)
  constructor
  · rcases digit with rfl|rfl|rfl
    · simpa using zero
    · simpa using den
    · simpa using den.neg
  · cases later with
    | false => simpa [forecast] using zero
    | true => exact den.shift beat

private theorem detect (h : Head m.clock k d v b 1600 4800)
    (le : j ≤ k) (low : Reads m.place 1 (m.Z^(k-j)*(v/b)-e-forecast m.clock later) 0)
    (digit : e = 0 ∨ e = 1 ∨ e = -1) : e = 0 ∧ j < k ∨ e = d ∧ j = k := by
  have scale : Reads m.place 1 b 1 := by simpa using m.tick.low h.back
  have first := ((m.tick.low h.front).div scale le_rfl one_ne_zero
    (by simp)).alter (div_one _)
  have future : Reads m.place 1 (forecast m.clock later) 0 := by
    cases later with
    | false => exact .zero
    | true =>
      simpa [forecast] using m.tick.low
        ((Price.one (c := m.clock)).distant (show 0 < beat by decide))
  have haveDigit : Reads m.place 1 (m.Z^(k-j)*(v/b)) e := by
    have seen := (low.add future).add (Reads.exact_of (m.place.cast e))
    simpa only [sub_add_cancel,zero_add] using seen
  have small := abs_lt.mp h.small
  rcases le.eq_or_lt with rfl|lt
  · have eq : Reads m.place 1 (v/b) e := by simpa using haveDigit
    have diff : Reads m.place 1 (↑(e-d):ℚ) 0 := by
      rw [Int.cast_sub]
      exact (eq.symm.sub first.symm).alter (sub_self _)
    exact .inr ⟨sub_eq_zero.mp (m.tick.clear.erase (by omega) diff),rfl⟩
  · have zero : Reads m.place 1 (m.Z^(k-j)) 0 := by
      simpa using m.tick.low ((Price.one (c := m.clock)).distant (Nat.sub_pos_of_lt lt))
    have test := haveDigit.symm.trans ((zero.mul first).alter (zero_mul _))
    exact .inl ⟨m.tick.clear.erase (by omega) test,lt⟩

private theorem landing (p : Layout m g target a) (h : Head m.clock k d v b 1600 4800)
    (le : j ≤ k) (o : Order g target s j e later)
    (out : Exit m.dial m.place n (m.Z^(k-j)*(v/b)-e-forecast m.clock later)) :
    Sight (witness m a) g m.clock target s n k d v b := by
  obtain ⟨unit,advance⟩ := cost (later := later) h.den o.digit
  have num := ((h.num.shift (k-j)).sub unit).sub advance
  have line : (m.clock.Z^(k-j)*v-e*b-forecast m.clock later*b)/b =
      m.Z^(k-j)*(v/b)-e-forecast m.clock later := by
    have nz := low_ne h.back
    rw [Rig.Z]
    field_simp
  obtain ⟨low,l,lt,w⟩ := m.closed num h.den h.back (by decide) (line.symm ▸ out)
  have next := p.reflected w
  have relaxed := next.weaken lt.le
  have hit := detect h le (line ▸ low) o.digit
  cases o with
  | dot strike =>
    have bit := strike.1
    obtain ⟨rfl,rfl⟩ : e = d ∧ j = k := by omega
    refine .inl ⟨_,strike,l,lt,?_⟩
    simpa [forecast] using next
  | wait pause =>
    have nz := h.nonzero
    refine .inr (.inl ⟨j,by omega,pause,?_⟩)
    simpa [forecast] using relaxed
  | rise valid =>
    have nz := h.nonzero
    refine .inr (.inr (.inl ⟨rfl,j,by omega,valid,?_⟩))
    simpa [forecast] using relaxed
  | stop =>
    obtain ⟨eq,same⟩ : (-1:ℤ) = d ∧ target = k := by omega
    exact .inr (.inr (.inr ⟨rfl,same.symm,eq.symm,by omega⟩))

theorem Layout.resolve (p : Layout m g target a) (h : Head m.clock k d v b 1600 4800)
    {x : ℚ} (site : a s x (m.clock.Z^k*v/b)) (run : ReturnHinge.Walk m.dial m.place n x) :
    Sight (witness m a) g m.clock target s n k d v b ∨
      (s = .band .reflection ∧ k = target ∧ d = -1 ∧ (v-d*b)/b = 0) := by
  obtain ⟨u,bound,eq⟩ := m.tick.observe h
  have loc : a s x (m.Z^k*(d+m.Z*u)) := by rw [← eq,← mul_div_assoc]; exact site
  have tree := p.cover h.gap h.nonzero h.small bound loc
  rcases tree.follow m.account run with ⟨y,⟨t,ne,strike,rest⟩,l,lt,w⟩ | ⟨z,test,out⟩
  · refine .inl (.inl ⟨t,strike,l,lt,y,?_,w⟩)
    have nz := low_ne h.back
    rw [orient_direct ne,sub_div,mul_div_cancel_right₀ _ nz,eq]
    exact rest
  · rcases test with ⟨i,le,e,f,order,rfl⟩|⟨ref,same,rfl,rfl⟩
    · exact .inl (landing p h le order (by rw [eq]; exact out))
    · have exit : Exit m.dial m.place n
          (m.Z*u/m.r^m.plate.frame+(1-m.dial.edge)) := by
        simpa only [show (↑(-1:ℤ):ℚ)+m.Z*u+1=m.Z*u by push_cast; ring] using out
      have exactEnd := m.finish bound.mem exit
      have nz := low_ne h.back
      refine .inr ⟨ref,same,rfl,?_⟩
      rw [sub_div,mul_div_cancel_right₀ _ nz,eq,exactEnd]
      ring

end Planar.Relay
