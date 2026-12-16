import MatrixMortality.ReturnResidue
import Mathlib.Tactic.NormNum

/-!
# Signed windows around the reflection

A disagreement in the first five places makes the inverse distance to
the pole vanish through degree one. Only three more places are needed
to resolve the other cases.
-/

namespace MatrixMortality.ReturnHinge

variable {q : ℚ} {s : Place q} {x y z e : ℚ} {n : ℕ}

/-- A coefficient of modulus one. -/
def Sign (x : ℚ) := x = 1 ∨ x = -1

theorem Sign.mem (h : Sign x) : x ∈ s.ring := by
  rcases h with rfl|rfl <;> simp

theorem Sign.neg (h : Sign x) : Sign (-x) := by
  rcases h with rfl|rfl <;> simp [Sign]

/-- Peeling a signed window leaves an integral tail. -/
inductive Signs (s : Place q) : ℕ → ℚ → Prop where
  | endAt {z : ℚ} (hz : z ∈ s.ring) : Signs s 0 z
  | next {n : ℕ} {x e : ℚ} (head : Sign e) (tail : Signs s n x) : Signs s (n+1) (e+q*x)

namespace Signs

theorem integral (h : Signs s n x) : x ∈ s.ring := by
  induction h with
  | endAt hz => exact hz
  | next head _ ih => exact s.ring.add_mem head.mem (s.ring.mul_mem s.small ih)

theorem negate (h : Signs s n x) : Signs s n (-x) := by
  induction h with
  | endAt hz => exact .endAt (s.ring.neg_mem hz)
  | @next k y b head _ ih =>
    rw [show -(b+q*y) = -b+q*(-y) by ring]
    exact .next head.neg ih

theorem shorter (h : Signs s (n+1) x) : Signs s n x := by
  induction n generalizing x with
  | zero => exact .endAt h.integral
  | succ n ih =>
    cases h with
    | next head tail => exact .next head (ih tail)

theorem copy (h : Signs s n x) (a : Reads s n y x) : Signs s n y := by
  induction h generalizing y with
  | endAt => exact .endAt a.integral
  | @next k u b head tail ih =>
    obtain ⟨d,hd,line⟩ := a.error
    have near : Reads s k (u+q^k*d) u := ⟨tail.integral,d,hd,rfl⟩
    rw [line,show b+q*u+q^(k+1)*d = b+q*(u+q^k*d) by ring]
    exact .next head (ih near)

theorem split (h : Signs s (n+1) x) :
    ∃ b u, Sign b ∧ Signs s n u ∧ x = b+q*u := by
  cases h with
  | next head tail => exact ⟨_,_,head,tail,rfl⟩

end Signs

/-- Evaluation with the lowest coefficient at the head. -/
def series (q : ℚ) : List ℚ → ℚ
  | [] => 0
  | x::xs => x+q*series q xs

theorem series_mem {xs : List ℚ} (h : ∀ v ∈ xs, v ∈ s.ring) :
    series q xs ∈ s.ring := by
  induction xs with
  | nil => exact s.ring.zero_mem
  | cons x xs ih =>
    exact s.ring.add_mem (h x (by simp))
      (s.ring.mul_mem s.small (ih (fun a ha => h a (by simp [ha]))))

theorem series_signs {xs : List ℚ} (h : ∀ v ∈ xs, Sign v) :
    Signs s xs.length (series q xs) := by
  induction xs with
  | nil => exact .endAt s.ring.zero_mem
  | cons x xs ih =>
    exact .next (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

/-- Leading disagreement before a specified cutoff, in units of two. -/
def Clash (s : Place q) (n : ℕ) (x : ℚ) :=
  ∃ k < n, ∃ b, (b = 2 ∨ b = -2) ∧ Reads s (k+1) x (q^k*b)

theorem Signs.compare {xs : List ℚ} {m : ℕ} (h : Signs s (m+xs.length) z)
    (hs : ∀ v ∈ xs, Sign v) :
    Clash s xs.length (series q xs-z) ∨
      ∃ w, Signs s m w ∧ z = series q xs+q^xs.length*w := by
  induction xs generalizing z with
  | nil => exact .inr ⟨z,h,by simp [series]⟩
  | cons v vs ih =>
    have head := hs v (by simp)
    have tail : ∀ e ∈ vs, Sign e := fun a ha => hs a (by simp [ha])
    obtain ⟨b,u,sb,su,rfl⟩ := h.split
    by_cases same : b = v
    · subst b
      rcases ih su tail with ⟨k,hk,c,sc,lead⟩ | ⟨w,sw,line⟩
      · refine .inl ⟨k+1,Nat.succ_lt_succ hk,c,sc,?_⟩
        have eq := lead.shift 1
        rw [show 1+(k+1)=k+1+1 by omega] at eq
        rw [series]
        convert eq using 1 <;> ring
      · exact .inr ⟨w,sw,by rw [line,series,List.length_cons]; ring⟩
    · have sign : v-b = 2 ∨ v-b = -2 := by
        rcases head with rfl|rfl
        · rcases sb with e|rfl
          · exact (same e).elim
          · norm_num
        · rcases sb with rfl|e
          · norm_num
          · exact (same e).elim
      have val := s.ring.sub_mem (series_signs (s := s) tail).integral su.integral
      exact .inl ⟨0,Nat.zero_lt_succ _,v-b,sign,by
        rw [pow_zero,one_mul]
        exact ⟨s.ring.sub_mem head.mem sb.mem,_,val,by rw [series]; ring⟩⟩

end MatrixMortality.ReturnHinge
