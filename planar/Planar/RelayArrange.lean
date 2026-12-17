import Planar.RelayIsolation

/-!
# Realizing every legal phrase as a labelled reel

The gap lengths may be arbitrarily large. Inserting silent ticks
preserves both the stamp checks and the exact pulse polynomial.
-/

namespace Planar.Relay
open Sieve Calendar Shuttle Shuttle.Scale MatrixMortality ReturnHinge

namespace Reel

/-- Any suffix of a legal reel. -/
structure From (g : Scale) (target : ℕ) (s : Cursor) (n : ℕ) (r : Reel) : Prop where
  start : (r.note 0).At g target s n
  next : ∀ i, i < r.last → (r.note i).Links g target (r.note (i+1))
  last : let a := r.note r.last
    Order g target a.seat (a.age+1) a.digit r.later

/-- Prepend one tick. -/
def cons (a : Note) (r : Reel) : Reel :=
  ⟨r.last+1,fun | 0 => a | i+1 => r.note i,r.later⟩

theorem signal_cons (a : Note) (r : Reel) (c : Clock) :
    (cons a r).signal c = c.Z*(a.digit + r.signal c) := by
  rw [signal,Finset.sum_range_succ',signal]
  change (∑ i ∈ Finset.range (r.last+1), c.Z^(i+1+1)*(r.note i).digit) +
    c.Z^(0+1)*(a.digit : ℚ) + c.Z^(r.last+1+1)*forecast c r.later = _
  rw [mul_add,mul_add c.Z (∑ _ ∈ _, _),Finset.mul_sum]
  simp only [pow_succ' c.Z (_+1),mul_assoc,pow_one,zero_add]
  ring

variable {g : Scale} {c : Clock} {target i j k n : ℕ} {r : Reel}
  {s t : Cursor} {d : ℤ} {v : ℚ} {later : Bool}

theorem From.cons (m : March g s n d t j) (p : From g target t j r) :
    From g target s n (Reel.cons ⟨s,n,d⟩ r) := by
  refine ⟨⟨rfl,rfl⟩,?_,p.last⟩
  rintro (_|i) hi
  · exact ⟨t,j,m,p.start⟩
  · exact p.next i (Nat.lt_of_succ_lt_succ hi)

/-- A suffix with its exact ticks remaining and value. -/
def Accounts (g : Scale) (c : Clock) (target : ℕ) (s : Cursor) (n k : ℕ) (v : ℚ) :=
  ∃ r, From g target s n r ∧ r.last+1 = k ∧ r.signal c = v

theorem Accounts.wait (h : Accounts g c target s (n+i) k v) :
    Accounts g c target s n (i+k) (c.Z^i*v) := by
  induction i generalizing n with
  | zero => simpa using h
  | succ i ih =>
    rw [show n+(i+1)=n+1+i by omega] at h
    obtain ⟨q,p,len,eq⟩ := ih h
    have step : March g s n 0 s (n+1) := .inl ⟨rfl,rfl,rfl⟩
    refine ⟨_,p.cons step,?_,?_⟩
    · change q.last+1+1 = _
      omega
    · rw [signal_cons,eq,pow_succ',mul_assoc]
      simp

theorem Accounts.finalTick (pos : 0 < target) (o : Order g target s j d later) :
    Accounts g c target s 0 j (c.Z^j*(d+forecast c later)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (o.positive pos).ne'
  let a : Note := ⟨s,i,d⟩
  let r : Reel := ⟨0,fun _ => a,later⟩
  have one : Accounts g c target s (0+i) 1 (c.Z*(d+forecast c later)) := by
    rw [zero_add]
    refine ⟨r,⟨⟨rfl,rfl⟩,fun _ h => (Nat.not_lt_zero _ h).elim,o⟩,rfl,?_⟩
    simp [signal,r,a,mul_add]
  rw [pow_succ,mul_assoc]
  exact one.wait

theorem Accounts.prepend (p : Accounts g c target t 0 k v) (hit : Strike g s j d t)
    (turn : t ≠ .band .reflection) :
    Accounts g c target s 0 (j+k) (c.Z^j*(d+v)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hit.2.1.ne'
  obtain ⟨q,valid,len,eq⟩ := p
  have step : March g s i d t 0 := .inr ⟨by rcases hit.1 with rfl | rfl <;> decide,turn,hit,rfl⟩
  have one : Accounts g c target s (0+i) (1+k) (c.Z*(d+v)) := by
    rw [zero_add]
    refine ⟨_,valid.cons step,?_,?_⟩
    · change q.last+1+1 = 1+k
      omega
    · rw [signal_cons,eq]
  rw [show i+1+k=i+(1+k) by omega,pow_succ,mul_assoc]
  exact one.wait

theorem arrange (pos : 0 < target) (p : Phrase g c target (.band .reflection) k v) :
    ∃ r, Booked g target r ∧ r.last+1 = k ∧ r.signal c = v := by
  have build {s : Cursor} {m : ℕ} {z : ℚ} (line : Phrase g c target s m z) :
      Accounts g c target s 0 m z := by
    induction line with
    | last ord => exact Accounts.finalTick pos ord
    | read hit ne _ ih => exact ih.prepend hit ne
  obtain ⟨q,ready,len,eq⟩ := build p
  exact ⟨q,⟨ready.start,ready.next,ready.last⟩,len,eq⟩

end Reel

end Planar.Relay
