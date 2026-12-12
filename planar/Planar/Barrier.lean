import Planar.BoundaryLine
import Planar.Miss

/-!
# Three check bits

The tenth, eleventh and twelfth bits of every cell are 110. A negative
pulse in either of the first two positions, or a positive pulse in the
last, produces a digit for which there is no continuation. This argument
only needs the leading term of the signal, not a periodic data stream.
-/

namespace Planar.Sieve.Ribbon
open Mortality Compiler Tape Flow
variable (r : Ribbon) {i k n : Nat} {x y d : Int} {t : Test}

private def marked (i k : Nat) (x y : Int) :=
  integerVector (r.word i*y-ink*P^k*x*r.base) (r.base*y)

private theorem unit_mul (hy : ¬P ∣ y) : ¬P ∣ r.base*y :=
  fun h => hy ((codingPrime_isPrime.int_dvd_mul h).resolve_left r.safe)

private theorem alarm (hy : ¬P ∣ y) (hd : P ∣ x-d*y)
    {l : List Bool} {b : Bool} {rest : List Int}
    (cell : (r.cell i).digits false=l.map dye ++ (dye b::rest))
    (bits : Chart.segment 0 l)
    (distinct : Chart.table.Only (ahead 0 l.length) ((if b then 1 else 0)-d) [])
    (lo : -100 ≤ (if b then 1 else 0)-d) (hi : (if b then 1 else 0)-d ≤ 30000)
    {h : List Bool} (hist : Chart.table.Seen 0 h)
    (hit : Hit t n h (r.marked i l.length x y)) : False := by
  let v := digits rest*r.base+P^rest.length*r.word (i+1)
  let z := (dye b*r.base+P*v)*y-ink*x*r.base
  have len : 13=l.length+1+rest.length := by
    have sz := congrArg List.length cell
    rw [List.length_append,List.length_map,List.length_cons] at sz
    change 13=_ at sz
    omega
  have split : r.word i=digits (l.map dye)*r.base+P^l.length*(dye b*r.base+P*v) := by
    rw [r.rotate i,entry,cell,digits_append,List.length_map,digits,cellBase,len,pow_add,pow_succ]
    unfold v; ring
  have eq : r.marked i l.length x y=wrap (l.map dye) z (r.base*y) := by
    rw [marked,wrap,split,List.length_map]
    unfold z; congr 1; ring
  rw [eq] at hit
  obtain ⟨_,_,after,run⟩ := Test.sweep bits (wrapped _ _ (r.unit_mul hy)) hist hit
  have see : Reads (integerVector z (r.base*y)) ((if b then 1 else 0)-d) := by
    refine ⟨⟨_,_,r.unit_mul hy,?_,.refl _⟩,lo,hi⟩
    rw [show z-ink*((if b then 1 else 0)-d)*(r.base*y)=
      P*(v*y)-(x-d*y)*(ink*r.base) by unfold z dye; split <;> ring]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left hd _)
  obtain ⟨_,bad,_⟩ := run.options after see distinct
  exact List.not_mem_nil bad

private theorem barred (hy : ¬P ∣ y) (hd : P ∣ x-d*y)
    (pos : d= -1 ∧ (k%13=9 ∨ k%13=10) ∨ d=1 ∧ k%13=11)
    {h : List Bool} (hist : Chart.table.Seen 0 h)
    (hit : Hit t n h (r.marked i k x y)) : False := by
  induction n using Nat.strong_induction_on generalizing k i h with
  | h n ih =>
    by_cases big : 13 ≤ k
    · let z := k-13
      have eq : r.marked i k x y=wrap ((r.cell i).digits false)
          (r.word (i+1)*y-ink*P^z*x*r.base) (r.base*y) := by
        have cut : P^k=P^13*P^z := by rw [← pow_add,Nat.add_sub_of_le big]
        rw [marked,r.rotate i,cut,wrap,show ((r.cell i).digits false).length=13 by rfl]
        unfold entry cellBase; congr 1; ring
      rw [eq,Cell.ordinary _ _ (by simp)] at hit
      obtain ⟨m,lt,after,run⟩ := Test.sweep (Cell.allowed _ _) (wrapped _ _ (r.unit_mul hy)) hist hit
      rw [show ((r.cell i).bits false).length=13 by rfl] at lt after
      exact ih m (by omega) (i := i+1) (k := z) (by unfold z; rcases pos with
        ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp <;> omega) after run
    let l : List Bool := [r.cell i != .endMark,false,false,false,false,false,true,false,false]
    rcases pos with ⟨rfl,p|p⟩|⟨rfl,p⟩
    · obtain rfl : k=9 := by omega
      exact r.alarm (b := true) (l := l) (rest := [ink,0,if r.cell i==.free then ink else 0])
        hy hd (by unfold l; cases r.cell i <;> rfl) (by unfold l; cases r.cell i <;> decide)
        (by unfold l; cases r.cell i <;> decide) (by decide) (by decide) hist hit
    · obtain rfl : k=10 := by omega
      exact r.alarm (b := true) (l := l++[true]) (rest := [0,if r.cell i==.free then ink else 0])
        hy hd (by unfold l; cases r.cell i <;> rfl) (by unfold l; cases r.cell i <;> decide)
        (by unfold l; cases r.cell i <;> decide) (by decide) (by decide) hist hit
    · obtain rfl : k=11 := by omega
      exact r.alarm (b := false) (l := l++[true,true]) (rest := [if r.cell i==.free then ink else 0])
        hy hd (by unfold l; cases r.cell i <;> rfl) (by unfold l; cases r.cell i <;> decide)
        (by unfold l; cases r.cell i <;> decide) (by decide) (by decide) hist hit

theorem secure (load : t.board.load=r.load) : t.Secure := by
  intro n k d D B off lead u hit
  have dx : ¬P ∣ D := by
    intro bad
    have := (dvd_sub_right bad).mp lead
    rcases off with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact (by decide : ¬P ∣ (-1:Int)) this
    · exact (by decide : ¬P ∣ (1:Int)) this
  rw [Key.pay,Pipe.chain_act] at hit
  have nz := (Pipe.drain (t.board.fee .three)).nz (wire_nonzero 0 1 (P^k*D) u.unit)
  have paid := Pipe.drain_limit dx u.unit
    (t.board.load.back nz (hit.localAt (t.board.load.nz nz)))
  let m := k-t.board.fee .three-1
  have power : P^k*D=P^(t.board.fee .three)*(P^(m+1)*D) := by
    rw [← mul_assoc,← pow_add,show t.board.fee .three+(m+1)=k by unfold m; omega]
  rw [power,load] at hit
  have move : SameLine (r.load.act (ray 1 (P^(m+1)*D) B))
      (r.marked 0 m D (B-P^(m+1)*D)) := by
    refine Pipe.follow (Pipe.port_act _ _ _ _) ?_
    rw [wire,Pipe.change_act,marked,pow_succ']
    exact scaled (s := P) (by decide) (by ring) (by ring)
  have unit : Fresh (B-P^(m+1)*D) := by
    unfold Fresh
    rw [sub_right_comm]
    exact dvd_sub u (dvd_mul_of_dvd_left (power_hit (by omega)) _)
  refine r.barred (d := d) unit.unit (unit.same lead) ?_ (h := []) rfl
    (hit.transfer ((r.load.congruent (Pipe.drain_act _ _ _)).trans move))
  have shift := t.board.shift
  unfold m
  rcases off with ⟨rfl,p⟩|⟨rfl,p⟩ <;> simp <;> omega

end Planar.Sieve.Ribbon
