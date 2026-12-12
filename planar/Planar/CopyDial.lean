import Planar.Current

/-! # Programming a dial with optional increments -/

namespace Planar.Shuttle.Board

/-- Advance until reaching v on a wheel of size m. -/
def write (m u v t : Nat) := (u+min t ((v+m-u)%m))%m

variable {i j k t m u v : Nat}

private theorem start (h : u<m) : write m u v 0=u := by
  simp [write,Nat.mod_eq_of_lt h]

private theorem done (h : u<m) (g : v<m) (l : m≤t) : write m u v t=v := by
  have lt := Nat.mod_lt (v+m-u) (show 0<m by omega)
  rw [write,min_eq_right (by omega),Nat.add_mod_mod,show u+(v+m-u)=v+m by omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt g]

private theorem one :
    write m u v (t+1)=write m u v t ∨ write m u v (t+1)=(write m u v t+1)%m := by
  by_cases h : t<(v+m-u)%m
  · right
    rw [write,write,min_eq_left h,min_eq_left h.le,Nat.mod_add_mod,Nat.add_assoc]
  · left
    rw [write,write,min_eq_right (by omega),min_eq_right (by omega)]

/-- From consecutive codes i,j at time zero to j,k at the next zero. -/
def route (i j k t : Nat) : Board :=
  ⟨t%period,write blue i j t,write red j k (t-handoff)⟩

theorem depart (a : i<blue) (b : j<blue) :
    route i j k 0=⟨0,i,j⟩ := by
  have late : j<red := b.trans (by decide)
  simp only [route,Nat.zero_mod,Nat.zero_sub,start a,start late]

theorem arrive (a : i<blue) (b : j<blue) (c : k<red) :
    route i j k period=⟨0,j,k⟩ := by
  have late : j<red := b.trans (by decide)
  rw [route,Nat.mod_self,done a b (by decide),done late c (by decide)]

theorem middle (a : i<blue) (b : j<blue) (pos : 0<t) (lt : t<period) :
    (route i j k t).Site .free := by
  have late : j<red := b.trans (by decide)
  refine ⟨⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩,
    fun h => ?_,fun _ => rfl,fun h => ?_⟩
  · change t%period=0 at h
    rw [Nat.mod_eq_of_lt lt] at h
    omega
  · change t%period=handoff at h
    rw [Nat.mod_eq_of_lt lt] at h
    subst t
    change write blue i j handoff=write red j k (handoff-handoff)
    rw [Nat.sub_self,done a b (by decide),start late]

theorem issue {q : Node} (a : i<blue) (fit : q.Fits) (lt : t<period) :
    ∃ p, (route i q.code k t).Permit q.side p ∧
      route i q.code k (t+1)=(route i q.code k t).tick p := by
  have b := (Node.size fit).2
  have late : q.code<red := b.trans (by decide)
  have time : (route i q.code k t).t=t := Nat.mod_eq_of_lt lt
  by_cases early : t<handoff
  · have read : (route i q.code k t).reading=q.code := by
      rw [reading,if_pos (time.trans_lt early)]
      change write red q.code k (t-handoff)=q.code
      rw [Nat.sub_eq_zero_of_le early.le,start late]
    have keep : ∀ p, p≠Pen.second → (route i q.code k t).Permit q.side p := by
      intro p h
      exact ⟨⟨q,fit,read,rfl⟩,fun _ => h,fun z => False.elim (by omega)⟩
    rcases one (m := blue) (u := i) (v := q.code) (t := t) with eq|inc
    · refine ⟨.still,keep _ (by decide),?_⟩
      simp [route,tick,Nat.mod_add_mod,Nat.sub_eq_zero_of_le early.le,
        Nat.sub_eq_zero_of_le (show t+1≤handoff from early),eq,start late,Nat.mod_eq_of_lt late,Nat.mod_eq_of_lt (show write blue i q.code t<blue from Nat.mod_lt _ (by decide))]
    · refine ⟨.first,keep _ (by decide),?_⟩
      simp only [route,tick,inc,Nat.mod_add_mod,Nat.sub_eq_zero_of_le early.le,
        Nat.sub_eq_zero_of_le (show t+1≤handoff from early),start late]
      simp [Nat.mod_eq_of_lt late]
  · have le : handoff≤t := Nat.le_of_not_gt early
    have read : (route i q.code k t).reading=q.code := by
      rw [reading,time,if_neg early]
      exact done a b (le_trans (by decide) le)
    have keep : ∀ p, p≠Pen.first → (route i q.code k t).Permit q.side p := by
      intro p h
      exact ⟨⟨q,fit,read,rfl⟩,fun z => False.elim (by omega),fun _ => h⟩
    have hold : write blue i q.code (t+1)=q.code := done a b (le_trans (by decide : blue≤handoff) (le.trans (Nat.le_succ _)))
    have fixed : write blue i q.code t=q.code := done a b ((by decide : blue≤handoff).trans le)
    rcases one (m := red) (u := q.code) (v := k) (t := t-handoff) with eq|inc
    · refine ⟨.still,keep _ (by decide),?_⟩
      have bound : write red q.code k (t-handoff)<red := Nat.mod_lt _ (by decide)
      simp [route,tick,show t+1-handoff=t-handoff+1 by omega,Nat.mod_add_mod,
        hold,fixed,eq,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt bound]
    · refine ⟨.second,keep _ (by decide),?_⟩
      simp [route,tick,show t+1-handoff=t-handoff+1 by omega,Nat.mod_add_mod,
        hold,fixed,inc,Nat.mod_eq_of_lt b]

end Planar.Shuttle.Board
