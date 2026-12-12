import MatrixMortality.Corner.Plant

/-! # The frontier of the tree is a list of complete packets -/

namespace MatrixMortality.Echo.Plate

/-- Restore each sibling pair, choosing its correction from its parent's index. -/
def deploy : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, a::w => (a+7*color k)::(a+7*color k+1)::deploy (k+1) w

theorem deploy_append (k : ℕ) (v w : List ℕ) :
    deploy k (v++w)=deploy k v++deploy (k+v.length) w := by
  induction v generalizing k with
  | nil => simp [deploy]
  | cons a v ih => simp [deploy,ih,add_assoc,add_comm 1]

variable {α : Type} (p : Plate α) (w : List ℕ)

theorem leaves_eq : p.leaves w=deploy w.length w := by
  suffices ∀ (i : ℕ) (v : List ℕ), w.drop i=v → i+v.length=w.length →
      (List.range' (2*(w.length+i)) (2*v.length)).map (p.row w)=deploy (w.length+i) v by
    simpa [leaves] using this 0 w (by simp) (by simp)
  intro i v
  induction v generalizing i with
  | nil => intros; simp [deploy]
  | cons x v ih =>
    intro head size
    have next := ih (i+1) (by rw [← List.drop_drop,head]; rfl)
      (by rw [List.length_cons] at size; omega)
    have letter : w.getI i=x := by
      have val := congrArg (fun z => z.getD 0 0) head
      simpa [List.getI,List.getD] using val
    have pair := p.children w (w.length+i)
    rw [child,if_neg (by omega),Nat.add_sub_cancel_left,letter] at pair
    have split : List.range' (2*(w.length+i)) (2*(x::v).length) =
        [2*(w.length+i),2*(w.length+i)+1] ++ List.range' (2*(w.length+(i+1))) (2*v.length) := by
      rw [List.length_cons,Nat.mul_succ,show 2*(w.length+(i+1))=2*(w.length+i)+1+1 by omega]
      rfl
    rw [split,List.map_append,next]
    simp only [List.map_cons,List.map_nil] at pair ⊢
    rw [pair,deploy,add_assoc]
    rfl

/-- Only the first address of each adjacent pair is stored. -/
def heads (s : Signal α) := (List.range' 0 p.half).map (fun i => p.addr s (2*i) 0)

theorem address_pair (s : Signal α) (i g : ℕ) :
    p.addr s (2*i) g=p.addr s (2*i) 0+7*g ∧
    p.addr s (2*i+1) g=p.addr s (2*i) 0+7*g+1 := by
  have even : 2*i%2=0 := by omega
  have odd : (2*i+1)%2=1 := by omega
  simp only [addr,stripe,even,odd,show (2*i+1)/4=(2*i)/4 by omega]
  omega

theorem heads_fit (q : List (Signal α)) : p.Fits (q.flatMap p.heads) := by
  intro a h
  obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  have high := p.addr_lt s (2*i+1) (by decide : 1<2)
  rw [(p.address_pair s i 1).2] at high
  have := p.odd_field s
  simp only [addr,stripe] at high ⊢
  omega

theorem heads_size (q : List (Signal α)) :
    (q.flatMap p.heads).length=p.half*q.length := by
  induction q with
  | nil => simp
  | cons a q ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [heads,add_comm]

private theorem strip_heads (s : Signal α) (k : ℕ) :
    p.Strip s 0 p.width (deploy k (p.heads s)) := by
  suffices ∀ i n k, p.Strip s (2*i) (2*n)
      (deploy k ((List.range' i n).map (fun l => p.addr s (2*l) 0))) from this 0 _ k
  intro i n
  induction n generalizing i with
  | zero => intro k; exact .nil _
  | succ n ih =>
    intro k
    obtain ⟨lo,hi⟩ := p.address_pair s i (color k)
    rw [List.range'_succ,List.map_cons,deploy,← hi,← lo,Nat.mul_succ]
    have next := ih (i+1) (k+1)
    rw [Nat.mul_succ] at next
    exact .cons (bit k) (.cons (bit k) next)

theorem loaded (q : List (Signal α)) (k : ℕ) :
    p.Bundle q (deploy k (q.flatMap p.heads)) := by
  induction q generalizing k with
  | nil => exact .nil
  | cons s q ih =>
    rw [List.flatMap_cons,deploy_append]
    exact .cons (p.strip_heads s k) (ih _)

variable {p} {q : List (Signal α)} {v : List ℕ}

theorem Bundle.reserved (h : p.Bundle q v) (a : ℕ) (mem : a∈v) :
    3≤a ∧ a<p.span := by
  have range {s : Signal α} {i n : ℕ} {z : List ℕ} (se : p.Strip s i n z)
      (hit : a∈z) : 3≤a ∧ a<p.span := by
    induction se with
    | nil => simp at hit
    | @cons i n g z b _ ih =>
      rcases List.mem_cons.mp hit with rfl|there
      · refine ⟨?_,p.addr_lt s i b⟩
        have enough : 4^2≤4^(p.tag s.1+2) := Nat.pow_le_pow_right (by decide) (by omega)
        unfold addr field
        omega
      · exact ih there
  induction h with
  | nil => simp at mem
  | cons head _ ih =>
    rcases List.mem_append.mp mem with here|there
    · exact range head here
    · exact ih there

theorem start_bundle (p : Plate α) (q : List (Signal α)) :
    p.Bundle q ((p.leaves (q.flatMap p.heads)).map p.low) := by
  rw [leaves_eq]
  have packet := p.loaded q (q.flatMap p.heads).length
  have same := List.map_congr_left (f := p.low) (g := id) (fun a h =>
    Nat.mod_eq_of_lt (packet.reserved a h).2)
  rwa [same,List.map_id_fun]

end MatrixMortality.Echo.Plate
