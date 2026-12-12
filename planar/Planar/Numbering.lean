import Planar.Gauge

/-!
# The divisibility mask

An ideal position has normalized length bias + width · w − c.
A reader that has to accept all multiples can ask only whether each
divisor of the period that divides an ideal length also divides the
candidate. Column and slot locks will suffice to read off the program.
-/

namespace Planar.Street.Gauge
open Mortality OneCounter Sieve Locks
variable (g : Gauge)

/-- Stride of the logical counter. -/
def stride := g.width*g.slots

/-- Slot on the absolute scale. -/
def level (x l : Nat) := g.slots*x+l

/-- Which of the thirty rows can have teeth. -/
def clock (x : Nat) := (g.weight*x)%30

/-- A program position with its counter test installed. -/
abbrev site (x s l c : Nat) := Road x (g.clock x) s l c

/-- Natural-number form of the length equation, without subtraction. -/
def Code (n w c : Nat) : Prop := n+c=g.bias+g.width*w

/-- Normalized length, in units of fourteen digits. -/
def address (w c : Nat) := g.bias+g.width*w-c

/-- Normalized length inside the comb. -/
def pack (x l c : Nat) := g.address (g.level x l) (ramp+c)

/-- Each ideal position can authorize all multiples of its length. -/
inductive Ideal : Nat → Nat → Prop
  | axis (w : Nat) : Ideal w 0
  | path (x c : Nat) (lo : 0<c) (hi : c≤ramp) : Ideal (g.level x 0) c
  | comb {x s l c : Nat} (pos : 0<l) (p : g.site x s l c) : Ideal (g.level x l) (ramp+c)

/-- A position transmits its divisibilities, not necessarily its value. -/
def Marks (n w c : Nat) : Prop :=
  ∀ d, d ∣ 30*g.stride → g.bias+g.width*w ≡ c [MOD d] → d ∣ n

/-- The mask is the union over all ideal positions. -/
def Legal (n : Nat) := ∃ w c, g.Ideal w c ∧ g.Marks n w c

/-- Physical exponents occupy every other seven-digit cell. -/
def valid (N : Nat) := ∃ n, N=14*n ∧ g.Legal n

variable {g} {x y w l c n m s : Nat}

theorem clock_lt (g : Gauge) (x : Nat) : g.clock x<30 := Nat.mod_lt _ (by decide)

theorem bounds (h : g.site x s l c) : l≤last ∧ c≤goal := h.bounds (g.clock_lt _)

theorem Ideal.bound (h : g.Ideal w c) : c≤ramp+goal := by
  cases h with
  | axis => omega
  | path => omega
  | comb _ p => exact Nat.add_le_add_left (bounds p).2 _

theorem enter (g : Gauge) (w : Nat) (h : c≤ramp+goal) :
    g.Code (g.address w c) w c := by
  have := g.room
  unfold Code address
  omega

theorem encode (g : Gauge) (x l : Nat) (h : c≤goal) :
    g.Code (g.pack x l c) (g.level x l) (ramp+c) :=
  g.enter _ (Nat.add_le_add_left h _)

theorem Code.size (h : g.Code n w c) (hc : c≤ramp+goal) : 100<n := by
  have := g.room
  unfold Code at h; omega

theorem Code.eq (h : g.Code n w c) (k : g.Code m w c) : n=m :=
  Nat.add_right_cancel (h.trans k.symm)

theorem Code.marks (h : g.Code n w c) : g.Marks n w c := by
  intro d _ eq
  rw [← h] at eq
  exact Nat.add_modEq_right_iff.mp eq

theorem exact_site (h : g.site x s l c) (code : g.Code n (g.level x l) (ramp+c)) :
    g.Legal n := by
  refine ⟨_,_,?_,code.marks⟩
  by_cases first : l=0
  · obtain ⟨_,rfl⟩ := h.start first
    subst l
    exact .path _ _ (by decide) le_rfl
  · exact .comb (by omega) h

theorem Legal.multiple (a : g.Legal n) (b : n ∣ m) : g.Legal m := by
  obtain ⟨w,c,h,r⟩ := a
  exact ⟨w,c,h,fun d dv eq => (r d dv eq).trans b⟩

theorem Legal.cycle (g : Gauge) (n : Nat) : g.Legal (n+30*g.stride) ↔ g.Legal n := by
  constructor
  · rintro ⟨w,c,p,r⟩
    exact ⟨w,c,p,fun d dv eq => (Nat.dvd_add_left dv).mp (r d dv eq)⟩
  · rintro ⟨w,c,p,r⟩
    exact ⟨w,c,p,fun d dv eq => dvd_add (r d dv eq) dv⟩

theorem valid_cycle (g : Gauge) (N : Nat) :
    g.valid (N+7*(60*g.stride)) ↔ g.valid N := by
  constructor
  · rintro ⟨n,eq,ok⟩
    have ge : 30*g.stride≤n := by omega
    refine ⟨n-30*g.stride,by omega,(Legal.cycle g _).mp ?_⟩
    rwa [Nat.sub_add_cancel ge]
  · rintro ⟨n,rfl,ok⟩
    exact ⟨n+30*g.stride,by omega,(Legal.cycle g _).mpr ok⟩

theorem valid_full (g : Gauge) (N : Nat) (h : 7*(60*g.stride) ∣ N) : g.valid N := by
  obtain ⟨k,rfl⟩ := h
  refine ⟨30*g.stride*k,by ring,0,0,.axis _,?_⟩
  exact fun _ dv _ => dvd_mul_of_dvd_left dv _

theorem valid_multiples {N M : Nat} (h : g.valid N) (dv : N ∣ M) : g.valid M := by
  obtain ⟨n,rfl,ok⟩ := h
  obtain ⟨k,rfl⟩ := dv
  exact ⟨n*k,mul_assoc _ _ _,ok.multiple (dvd_mul_right _ _)⟩

end Planar.Street.Gauge
