import Planar.Deliver

/-!
# From a halting computation to a word

An ordinary U2 edge takes one instruction, except on a zero branch,
where a second instruction removes the extra factor of two. State 278
can finish by writing its own return label.
-/

namespace Planar.Drum
open Mortality Sieve SourceMachine
open Mortality.OneCounter (primeClock primeClock_succ_zero primeClock_succ_one)

/-- An initial register holding the code of label 1. -/
def initialWord := 28912057932946784906865408023198445638021*card 1

theorem initial_label : Labeled 1 initialWord := by unfold Labeled; decide

/-- Initial point on input n. -/
def first (n : Nat) : Point := ⟨0,initialWord,2^n⟩

private theorem check (x : Nat) : Check (6*x) (x%12+1) := by
  right
  omega

private theorem restore {s t z x u : Nat} (lo : s≤1023) (hi : t≤278)
    (label : Labeled s u) (r : Rule s (512+t) 36 1 z)
    (test : Check (6*(5^35*(2*x))) z) :
    ∃ w, Labeled t w ∧ Travel ⟨0,u,x⟩ ⟨0,w,5^37*(5^37*x)⟩ := by
  obtain ⟨v,word,firstHalf⟩ := dispatch lo (by omega) r label (x := 2*x) (y := x)
    (by ring) test
  obtain ⟨w,endAt,secondHalf⟩ := dispatch (by omega : 512+t≤1023) (by omega)
    (Rule.restore rfl) word (y := 5^37*(2*x)) (x := 5^37*x) (by ring) (.inl rfl)
  exact ⟨w,endAt,firstHalf.trans secondHalf⟩

private theorem program {q p : Configuration} {w : Nat}
    (step : u2Step q=some p) (start : Labeled q.state w) (k : Nat) :
    ∃ j v, Labeled p.state v ∧ Travel ⟨0,w,data q k⟩ ⟨0,v,data p j⟩ := by
  have dest := (u2Step_state_bounds step).2
  obtain ⟨s,u,v⟩ := q
  unfold u2Step at step
  cases edge : u2At s with
  | none => simp [edge] at step
  | some op =>
    have hs : s≤1023 := (u2At_state_bounds edge).2.trans (by decide)
    have fire : execute op ⟨s,u,v⟩=some p := by simpa [edge] using step
    cases op with
    | halt => contradiction
    | inc side t =>
      cases side with
      | zero =>
        obtain rfl : p=⟨t,u+1,v⟩ := (Option.some.inj fire).symm
        change t≤278 at dest
        refine ⟨k+37,?_⟩
        simp only [data,clock,primeClock_succ_zero,Nat.mul_left_comm 2 (5^37)]
        exact dispatch hs (by omega) (.riseLeft edge) start
          (x := 2*primeClock u v k) (y := primeClock u v k) (by ring) (.inl rfl)
      | one =>
        obtain rfl : p=⟨t,u,v+1⟩ := (Option.some.inj fire).symm
        change t≤278 at dest
        refine ⟨k+37,?_⟩
        simp only [data,clock,primeClock_succ_one,Nat.mul_left_comm 3 (5^37)]
        exact dispatch hs (by omega) (.riseRight edge) start
          (x := 3*primeClock u v k) (y := primeClock u v k) (by ring) (.inl rfl)
    | dec side t j =>
      cases side with
      | zero =>
        cases u with
        | zero =>
          obtain rfl : p=⟨j,0,v⟩ := (Option.some.inj fire).symm
          change j≤278 at dest
          refine ⟨k+37+37,?_⟩
          simp only [data,clock]
          have free := left_zero v k
          exact restore hs dest start
            (.leftEmpty edge (Nat.mod_lt _ (by decide)) (by
              rw [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 12),Nat.mul_mod,show 5^35%4=1 by decide]
              omega)) (check (5^35*(2*primeClock 0 v k)))
        | succ u =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj fire).symm
          change t≤278 at dest
          refine ⟨k+37,?_⟩
          simp only [data,clock,primeClock_succ_zero]
          exact dispatch hs (by omega) (.fallLeft edge (Nat.mod_lt _ (by decide)))
            start (by ring) (check _)
      | one =>
        cases v with
        | zero =>
          obtain rfl : p=⟨j,u,0⟩ := (Option.some.inj fire).symm
          change j≤278 at dest
          refine ⟨k+37+37,?_⟩
          simp only [data,clock]
          have free := right_zero u k
          exact restore hs dest start
            (.rightEmpty edge (Nat.mod_lt _ (by decide)) (by
              rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 12),Nat.mul_mod,show 5^35%3=2 by decide]
              omega)) (check (5^35*(2*primeClock u 0 k)))
        | succ v =>
          obtain rfl : p=⟨t,u,v⟩ := (Option.some.inj fire).symm
          change t≤278 at dest
          refine ⟨k+37,?_⟩
          simp only [data,clock,primeClock_succ_one]
          exact dispatch hs (by omega) (.fallRight edge (Nat.mod_lt _ (by decide)))
            start (by ring) (check _)

private theorem reaches {n : Nat} {p : Configuration}
    (run : Reaches u2Step (initialConfiguration n) p) :
    ∃ k w, Labeled p.state w ∧ Travel (first n) ⟨0,w,data p k⟩ := by
  induction run with
  | refl =>
    refine ⟨0,initialWord,initial_label,?_⟩
    simp only [data,initialConfiguration,primeClock,pow_zero,mul_one]
    exact .refl _
  | tail _ step ih =>
    obtain ⟨k,w,label,prior⟩ := ih
    obtain ⟨j,v,endAt,path⟩ := program step label k
    exact ⟨j,v,endAt,prior.trans path⟩

theorem compile {n : Nat} (halt : U2Halts n) :
    ∃ w y, w ≡ stop [MOD width] ∧ Travel (first n) ⟨0,w,y⟩ := by
  obtain ⟨l,r,run⟩ := halt
  obtain ⟨k,u,mem,path⟩ := reaches run
  obtain ⟨v,w,label,lastStep⟩ := finish mem (data (haltConfiguration l r) k)
  exact ⟨v,w,label,path.trans lastStep⟩

end Planar.Drum
