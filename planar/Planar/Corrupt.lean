import Planar.Active

/-! # A discrepancy at the first bit of the next block -/

namespace Planar.Sieve
open Mortality Compiler Tape Chart

variable {t : Test} {n : Nat} {b : Bool} {f : Flag} {h : List Bool} {u v d : Int}

theorem Flag.shifted (last : f.bits <:+ h) (mark : f=.zero → b=true) (d : Int) :
    Flag.isolated (h++[b]) d := by
  have free : Flag.isolated (f.bits++[b]) 1 := by
    cases f <;> cases b <;> first | decide | contradiction
  obtain ⟨l,rfl⟩ := last
  rw [List.append_assoc]
  have tail (g : Flag) : g.bits <:+ l++(f.bits++[b]) → g.bits <:+ f.bits++[b] :=
    fun p => List.suffix_of_suffix_length_le p (List.suffix_append _ _) (by simp [Flag.size])
  exact ⟨mt (tail _) free.1,mt (tail _) free.2.1,mt (tail _) free.2.2.1,
    mt (tail _) free.2.2.2.1,fun m => absurd (free.2.2.2.2 (tail _ m)) (by decide)⟩

theorem Hit.corrupt (run : Hit t n (h++[b]) ((Pipe.cut (dye b)).act (integerVector u v)))
    (last : f.bits <:+ h) (mark : f=.zero → b=true)
    (safe : ¬P ∣ v) (bad : d= -1 ∨ d=2 ∨ d=3)
    (low : P^2 ∣ u-dye b*v-P*(ink*d*v)) : False := by
  obtain ⟨m,eq⟩ := low
  let y := ink*d*v+P*m
  have same : SameLine ((Pipe.cut (dye b)).act (integerVector u v)) (integerVector y v) := by
    rw [Pipe.cut_act]
    exact scaled (s := P) (by decide) (by unfold y; linear_combination eq) rfl
  have see : Reads (integerVector y v) d := by
    refine ⟨⟨_,_,safe,?_,.refl _⟩,by omega,by omega⟩
    unfold y
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨bit,eq,_⟩ := (run.transfer same).alone see (Flag.shifted last mark d)
  split at eq <;> omega

theorem Hit.overrun {s A e : Int} {q : Chart}
    (run : Hit t n (h++[b]) ((Pipe.cut (dye b)).act (crest q s A v)))
    (last : f.bits <:+ h) (mark : f=.zero → b=true)
    (safe : ¬P ∣ v) (bad : d= -1 ∨ d=2 ∨ d=3)
    (low : Z ∣ s*A-e*v)
    (acc : P^2 ∣ q.tag+e-dye b-P*(ink*d)) : False := by
  refine run.corrupt last mark safe bad ?_
  rw [show q.tag*v+s*A-dye b*v-P*(ink*d*v)=
    (q.tag+e-dye b-P*(ink*d))*v+(s*A-e*v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left acc _) ((show P^2 ∣ Z by decide).trans low)

/-- The first pulse after the split is read relative to the R background. -/
def amplitude := (q 0).tag+ink-r.tag

/-- Gain difference one block later. -/
def spill := (G-amplitude)/Z

theorem spilled : G=amplitude+Z*spill := by decide

theorem spill_first {E i : Int} (low : Z ∣ E-(spill+amplitude*i)) :
    P ∣ E-ink*(1+i) := by
  rw [show E-ink*(1+i)=E-(spill+amplitude*i)+(spill-ink)+(amplitude-ink)*i by ring]
  exact dvd_add (dvd_add (block_low low) (by decide)) (dvd_mul_of_dvd_left (by decide) _)

theorem spill_nonzero {E i : Int} (lo : |i|≤800) (low : Z ∣ E-(spill+amplitude*i)) :
    ¬Z ∣ E := by
  intro bad
  have rem := (dvd_sub_right (block_low bad)).mp (spill_first low)
  have eq := (codingPrime_isPrime.int_dvd_mul rem).resolve_left (by decide)
  have one : 1+i=0 := by
    by_contra nz
    exact small_unit nz (by have := abs_le.mp lo; rw [abs_lt]; omega) eq
  have e : i= -1 := by omega
  rw [e] at low
  exact (by decide : ¬Z ∣ spill+amplitude*(-1)) ((dvd_sub_right bad).mp low)

end Planar.Sieve
