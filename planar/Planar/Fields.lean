import Planar.Masks

/-! # Exactness of the four superposed fields -/

namespace Planar.Prism.Graph
open Mortality Compiler Tape Sieve
noncomputable section

variable {V : Type} (g : Graph V)

/-- The old mark and all the forbidden differences. -/
def links (i : V) (t : Int) (k : Nat) :=
  g.u.row fun r => g.memory i r+0*spot r+t*g.wall (r-k)

/-- The compulsory choice. -/
def lock (t : Int) (k : Nat) :=
  g.u.row fun r => -spot r+0*spot r+t*g.key (r-k)

/-- Two copies of the input, with successive central biases. -/
def test (d t : Int) (k : Nat) :=
  g.u.row fun r => g.backing r+d*spot r+(-t)*g.note (r-k)

/-- Fields followed by a guard which breaks any run of zeros. -/
def fields (i : V) (d t : Int) (k : Nat) :=
  g.links i t k ++ (g.lock t k ++ (g.test d t k ++ (g.test (d+1) t k ++ [1])))

theorem length (i : V) (d t : Int) (k : Nat) :
    (g.fields i d t k).length=4*g.u.width+1 := by
  simp only [fields,links,lock,test,List.length_append,Ruler.row_length,List.length_cons,List.length_nil]
  omega

private theorem both (i : V) (d t : Int) (k : Nat) (r : Int) (small : -100≤d ∧ d≤101) (b : Bit t) :
    Mild (g.memory i r+0*spot r+t*g.wall (r-k)) ∧
    Mild (-spot r+0*spot r+t*g.key (r-k)) ∧
    Mild (g.backing r+d*spot r+(-t)*g.note (r-k)) := by
  have note := g.note_bound (r-k)
  refine ⟨?_,?_,?_⟩
  · simp only [Mild,memory,spot,wall,zero_mul,add_zero]
    split_ifs <;> simp only [mul_zero,mul_one] <;> unfold Bit at b <;> omega
  · simp only [Mild,spot,key,zero_mul,add_zero]
    split_ifs <;> simp only [mul_zero,mul_one] <;> unfold Bit at b <;> omega
  · rcases b with rfl|rfl <;> simp only [Mild,spot,backing,neg_zero,zero_mul,neg_mul,one_mul] <;>
      split_ifs <;> simp only [mul_zero,mul_one] <;> omega

theorem mild (i : V) (d t : Int) (k : Nat) (small : -100≤d ∧ d≤100) (b : Bit t) :
    Every Mild (g.fields i d t k) := by
  simp only [fields,links,lock,test,Every,List.forall_mem_append,Ruler.row_all]
  exact ⟨fun r _ _ => (g.both i d t k r (by omega) b).1,
    fun r _ _ => (g.both i d t k r (by omega) b).2.1,
    fun r _ _ => (g.both i d t k r (by omega) b).2.2,
    fun r _ _ => (g.both i (d+1) t k r (by omega) b).2.2,
    by simp [Mild]⟩

theorem force {i : V} {d t : Int} {k : Nat} (b : Bit t)
    (read : Every Bit (g.fields i d t k)) :
    t=1 ∧ ∃ j, k=g.u.loc j ∧ g.edge i j ∧ d=g.label j := by
  simp only [fields,links,lock,test,Every,List.forall_mem_append,Ruler.row_all] at read
  obtain ⟨link,check,x,y,_⟩ := read
  have here := check 0 (by omega) (by omega)
  have selected : t=1 ∧ ∃ j, (0:Int)-k = -g.atV j := by
    simp only [spot,ite_true,zero_mul,add_zero,key,Bit] at here
    split at here
    · next h => exact ⟨by unfold Bit at b; omega,h⟩
    · omega
  obtain ⟨rfl,j,eq⟩ := selected
  have same : k=g.u.loc j := by unfold atV at eq; omega
  subst k
  refine ⟨rfl,j,rfl,?_,?_⟩
  · by_contra bad
    have room := g.range i
    have hit := link (g.atV i) (by omega) (by omega)
    have block : g.wall (g.atV i-g.u.loc j)=1 := if_pos ⟨i,j,bad,rfl⟩
    simp [memory,spot,block,Bit] at hit
  · have x0 := x 0 (by omega) (by omega)
    have y0 := y 0 (by omega) (by omega)
    have back : g.backing 0=0 := if_neg (by rintro ⟨_,_,ne,_⟩; exact ne rfl)
    have pick : g.note (0-g.u.loc j)=g.label j := by rw [zero_sub]; exact g.read_note _
    simp only [back,spot,ite_true,mul_one,neg_mul,one_mul,pick,Bit] at x0 y0
    omega

theorem fits {i j : V} (ok : g.edge i j) :
    Every Bit (g.fields i (g.label j) 1 (g.u.loc j)) := by
  have col (c : Int) (b : Bit c) (r : Int) :
      Bit (g.backing r+(g.label j+c)*spot r+(-1)*g.note (r-g.u.loc j)) := by
    by_cases zero : r=0
    · subst r
      have back : g.backing 0=0 := if_neg (by rintro ⟨_,_,ne,_⟩; exact ne rfl)
      change Bit (g.backing 0+(g.label j+c)*spot 0+(-1)*g.note (0-g.atV j))
      rw [back,zero_sub,g.read_note]
      simp only [Bit,spot,ite_true] at b ⊢
      omega
    · simpa [spot,zero,sub_eq_add_neg,atV] using g.off j zero
  simp only [fields,links,lock,test,Every,List.forall_mem_append,Ruler.row_all]
  refine ⟨fun r _ _ => ?_,fun r _ _ => ?_,fun r _ _ => ?_,fun r _ _ => col 1 (.inr rfl) r,
    by simp [Bit]⟩
  · by_cases h : r=g.atV i
    · subst r
      have clear : g.wall (g.atV i-g.u.loc j)=0 := g.wall_clear ok
      simp [memory,spot,clear,Bit]
    · simp only [memory,spot,if_neg (sub_ne_zero.mpr h),zero_mul,one_mul,zero_add,wall]
      split <;> simp [Bit]
  · by_cases zero : r=0
    · subst r
      have hit : g.key (0-g.u.loc j)=1 := if_pos ⟨j,zero_sub _⟩
      rw [hit]; simp [spot,Bit]
    · simp only [spot,if_neg zero,neg_zero,zero_mul,one_mul,zero_add,key]
      split <;> simp [Bit]
  · simpa only [add_zero] using col 0 (.inl rfl) r

end
end Planar.Prism.Graph
