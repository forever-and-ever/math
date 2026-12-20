import MatrixMortality.SpindleCore
import MatrixMortality.SpindleStack

/-! # The exact order on stacks of pairs -/

namespace MatrixMortality.Spindle

private theorem same_depth {p : ℚ} {i j : ℕ} (hp : 0 < p) (hp' : p < 1)
    (e : p^i = p^j) : i = j :=
  pow_right_injective₀ hp hp'.ne e

private theorem match_address {x y : ℚ} (hx : Tail x) (hy : Tail y) {i j k l : ℕ}
    (h : address i j (turn x) = address k l (turn y)) : i = k ∧ j = l ∧ x = y := by
  have l₁ := hx.loaded.toHead
  have l₂ := hy.loaded.toHead
  have e₂ := (l₁.two i j).symm.trans ((congrArg Eye.two.size h).trans (l₂.two k l))
  have e₃ := (l₁.three i j).symm.trans ((congrArg Eye.three.size h).trans (l₂.three k l))
  obtain rfl := same_depth Eye.two.v_pos Eye.two.v_lt e₂
  obtain rfl := same_depth Eye.three.v_pos Eye.three.v_lt e₃
  have nz : u^i*d^j ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num [u]))
    (pow_ne_zero _ (by norm_num [d]))
  exact ⟨rfl,rfl,turn_inj hx.inside hy.inside (mul_left_cancel₀ nz h)⟩

/-- A stack is a permissible starting point, even when its own
depths violate the two comparisons. -/
def seed (s : List (ℕ × ℕ)) : Seed := by
  suffices h : |stack 0 s| ≤ 1/10^12 ∧ Deep (stack 0 s) from
    ⟨stack 0 s, by linarith only [(abs_le.mp h.1).1], (abs_le.mp h.1).2, h.2⟩
  cases s with
  | nil => exact ⟨by norm_num [stack],origin.deep⟩
  | cons p s =>
    obtain ⟨i,j⟩ := p
    have h := (Tail.empty.stack s).loaded.toHead
    have b := h.size (show 8 ≤ 5*i+8 by omega) (show 10 ≤ 5*j+10 by omega)
    refine ⟨b.trans (by norm_num [u,d]), ?_⟩
    intro e
    rw [stack, push]
    cases e with
    | two =>
      rw [h.two, Eye.size_v]
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2)
        (by norm_num) (show 1 ≤ 5*i+8 by omega)).trans_eq (pow_one _)
    | three =>
      rw [h.three, Eye.size_v]
      exact (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/3)
        (by norm_num) (show 1 ≤ 5*j+10 by omega)).trans_eq (pow_one _)

theorem seed_point (s : List (ℕ × ℕ)) : (seed s).point = stack 0 s := rfl

variable {s t : List (ℕ × ℕ)}

theorem stack_injective : Function.Injective (stack 0) := by
  intro s
  induction s with
  | nil =>
    rintro (_ | ⟨⟨i,j⟩,t⟩) e
    · rfl
    · exact False.elim ((Tail.empty.stack t).loaded.toHead.live _ _ e.symm)
  | cons p s ih =>
    obtain ⟨i,j⟩ := p
    rintro (_ | ⟨⟨k,l⟩,t⟩) e
    · exact False.elim ((Tail.empty.stack s).loaded.toHead.live _ _ e)
    · obtain ⟨a,b,c⟩ := match_address (Tail.empty.stack s) (Tail.empty.stack t) e
      have he : i = k := by omega
      have hf : j = l := by omega
      rw [he, hf, ih c]

/-- Reachability by increasing the two clock counts on the top pair,
then pushing zero or more pairs of nonnegative counts. -/
inductive Build : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | empty : Build [] []
  | grow {i j k l : ℕ} {s : List (ℕ × ℕ)} :
      Fits k l → Build ((i,j) :: s) ((i+k,j+l) :: s)
  | push {i j : ℕ} {s t : List (ℕ × ℕ)} :
      Fits i j → Build s t → Build s ((i,j) :: t)

private theorem Build.write (h : Build s t) : Hit (seed s) (stack 0 t) := by
  induction h with
  | empty => exact .start
  | @grow i j k l s fit =>
    have big : Fits (5*k) (5*l) := by
      obtain ⟨a,b⟩ := fit
      exact ⟨by omega,by omega⟩
    have st : Stops (seed ((i,j)::s)) (5*(i+k)+8) (5*(j+l)+10) (turn (stack 0 s)) :=
      ⟨5*i+8,5*j+10,5*k,5*l,rfl,by omega,by omega,big⟩
    exact st.write
  | push fit _ ih => exact ((pad _ _).mpr fit).write ih.turn

private theorem early {i j : ℕ}
    (h : Stops (seed s) (5*i+8) (5*j+10) (turn (stack 0 t))) : Build s ((i,j)::t) := by
  obtain ⟨k,l,m,n,hx,hi,hj,hm,hn⟩ := h
  cases s with
  | nil => exact False.elim ((Tail.empty.stack t).loaded.toHead.live k l hx.symm)
  | cons p s =>
    obtain ⟨a,b⟩ := p
    obtain ⟨e,f,g⟩ := match_address (Tail.empty.stack s) (Tail.empty.stack t) hx
    have eq := stack_injective g
    obtain ⟨y,ey⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    obtain ⟨z,ez⟩ := Nat.exists_eq_add_of_le (show b ≤ j by omega)
    rw [ey,ez,eq]
    exact .grow ⟨by omega, by omega⟩

/-- The exact reachability relation between encoded stacks. -/
theorem order (s t : List (ℕ × ℕ)) : Hit (seed s) (stack 0 t) ↔ Build s t := by
  refine ⟨?_, Build.write⟩
  induction t with
  | nil =>
    intro w
    have e := (return_iff _).mp w
    have key : s = [] := stack_injective (show stack 0 s = stack 0 [] from e)
    rw [key]
    exact .empty
  | cons p t ih =>
    obtain ⟨i,j⟩ := p
    intro w
    have tail := Tail.empty.stack t
    rcases (decode_from tail.loaded (5*i+8) (5*j+10)).mp w with ⟨fit,hy⟩ | st
    · have hi : 1/4 ≤ turn (stack 0 t) := by linarith only [tail.loaded.lo]
      exact .push ((pad i j).mp fit) (ih (cut_turn tail.inside hy hi))
    · exact early st

/-- The depths of a single counter pair. -/
def cell (n m : ℕ) : List (ℕ × ℕ) := [(n+2*m,n+3*m)]

/-- Each step in either coordinate is a dilation independent of the other. -/
theorem cell_point (n m : ℕ) :
    (seed (cell n m)).point = v^(5*n+4)*q^(5*m+2) := by
  rw [seed_point,cell,stack,push,stack,address,show turn 0 = 1 by norm_num [turn]]
  unfold v q
  rw [mul_one, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add, ← pow_add]
  congr 2 <;> omega

/-- The unrestricted binary orbit induces exactly the product order on ℕ². -/
theorem grid (i j n m : ℕ) :
    Hit (seed (cell i j)) (seed (cell n m)).point ↔ i ≤ n ∧ j ≤ m := by
  rw [seed_point, order]
  constructor
  · intro h
    unfold cell at h
    generalize ht : [(n+2*m,n+3*m)] = w at h
    cases h with
    | grow fit =>
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj (List.cons.inj ht).1
      obtain ⟨a,b⟩ := fit
      constructor <;> omega
    | push _ h =>
      obtain rfl := (List.cons.inj ht).2
      cases h
  · rintro ⟨h₁,h₂⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h₂
    unfold cell
    rw [show i+k+2*(j+l) = i+2*j+(k+2*l) by omega,
      show i+k+3*(j+l) = i+3*j+(k+3*l) by omega]
    exact .grow ⟨by omega,by omega⟩

end MatrixMortality.Spindle
