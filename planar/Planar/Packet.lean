import Planar.Machine

/-!
# Recovering the source and the proposed successor

Only the last 33 base-five digits of the register are needed.
Clearing a denominator of two or three retains every one of them.
-/

namespace Planar.Drum
open Mortality Sieve

/-- The register modulus. -/
abbrev width : Nat := 5^33

/-- First position after the arithmetic prefix. -/
def Header (s c b u : Nat) :=
  (2+b)*u ≡ 5*(c*card s)+(2+b)*b [MOD 5^15]

/-- Bits appended through the eighteenth beat. -/
def Packet (u m v : Nat) :=
  v ≡ 5^17*u+m [MOD 5^32]

/-- A source instruction and a proposed test. -/
def Gate (v z : Nat) :=
  ∃ s t c b u, s≤278 ∧ t≤278 ∧ Rule s t c b z ∧ Header s c b u ∧ Packet u (message t z) v

/-- Multipliers left by repeated twos and threes before the first division. -/
def Gain (c : Nat) := c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=9

variable {s t c d b j u v w z x y : Nat}

theorem Rule.gain (h : Rule s t c b z) : Gain c := by
  have := h.bounds.1
  unfold Gain; omega

theorem Header.last (h : Header s c b u) (bit : b≤1) : u%5=b := by
  have low : (2+b)*u ≡ 5*(c*card s)+(2+b)*b [MOD 5] :=
    Nat.ModEq.of_dvd (by decide : 5 ∣ 5^15) h
  unfold Nat.ModEq at low
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega

private theorem factor (a : Gain c) (h : c*card s ≡ c*card t [MOD 5^14]) :
    card s=card t := by
  have co : Nat.Coprime (5^14) c := by rcases a with rfl|rfl|rfl|rfl|rfl <;> decide
  exact (Nat.ModEq.cancel_left_of_coprime co h).eq_of_lt_of_lt (card_lt s) (card_lt t)

theorem Header.unique (hs : s≤278) (ht : t≤278) (a : Gain c) (f : Gain d)
    (hb : b≤1) (hj : j≤1) (h : Header s c b u) (k : Header t d j w)
    (same : u ≡ w [MOD 5^15]) : s=t ∧ c=d ∧ b=j := by
  have lo := h.last hb
  have hi := k.last hj
  have eq : b=j := lo.symm.trans (Eq.trans (same.of_dvd (by decide : 5 ∣ 5^15)) hi)
  clear hi
  subst j
  have low : 5*(c*card s)+(2+b)*b ≡ 5*(d*card t)+(2+b)*b [MOD 5^15] :=
    (Nat.ModEq.symm h).trans ((same.mul_left _).trans k)
  have congr : c*card s ≡ d*card t [MOD 5^14] := by
    have e := Nat.ModEq.add_right_cancel' ((2+b)*b) low
    exact Nat.ModEq.mul_left_cancel' (by decide : 5≠0) e
  have tiny : c*card s ≡ d*card t [MOD 125] := congr.of_dvd (by decide)
  have ident : c=d := by
    unfold Nat.ModEq at tiny
    rw [Nat.mul_mod,card_low,Nat.mul_mod d,card_low] at tiny
    unfold Gain at a f
    omega
  subst d
  exact ⟨card_inj hs ht (factor a congr),rfl,rfl⟩

theorem Packet.unique {m n : Nat} (hm : m<5^17) (hn : n<5^17)
    (h : Packet u m v) (k : Packet w n v) : m=n ∧ u ≡ w [MOD 5^15] := by
  have eq := (Nat.ModEq.symm h).trans k
  have low : 5^17*u+m ≡ 5^17*w+n [MOD 5^17] := eq.of_dvd (by decide)
  have same : m=n := by
    simp only [Nat.ModEq,Nat.mul_add_mod,Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hn] at low
    exact low
  subst n
  exact ⟨rfl,Nat.ModEq.mul_left_cancel' (by decide : 5^17≠0) (Nat.ModEq.add_right_cancel' m eq)⟩

theorem Gate.unique (a : Gate v z) (d : Gate v y) : z=y := by
  obtain ⟨_,t,_,_,_,_,ht,r,_,p⟩ := a
  obtain ⟨_,j,_,_,_,_,hj,l,_,q⟩ := d
  have eq := (p.unique (message_lt _ _) (message_lt _ _) q).1
  exact (message_inj ht hj r.bounds.2.2 l.bounds.2.2 eq).2

theorem checkPacket (hs : s≤278) (a : Gain c) (hb : b≤1) (h : Header s c b u)
    (hm : x<5^17) (sent : Packet u x v) (g : Gate v z) :
    ∃ t, t≤278 ∧ Rule s t c b z ∧ x=message t z := by
  obtain ⟨j,t,d,i,w,hj,ht,r,head,p⟩ := g
  obtain ⟨msg,same⟩ := sent.unique hm (message_lt _ _) p
  obtain ⟨rfl,rfl,rfl⟩ := h.unique hs hj a r.gain hb r.bit head same
  exact ⟨t,ht,r,msg⟩

end Planar.Drum
