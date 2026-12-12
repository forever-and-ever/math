import Planar.Fractions

/-! # The numerical effect of a complete command -/

namespace Planar.Sieve
open Mortality Compiler Tape
open Planar.Shuttle (Ratio Drop)

/-- Arcs before checking the destination against the table. -/
inductive Move (b : Board) (n : Nat) : Nat → Prop
  | grow : Move b n (n+b.rise)
  | pay {m : Nat} (space : 2*b.fee<m) (law : Drop (n+b.delay) (m+b.fee)) : Move b n m

theorem Move.pos {b : Board} {n m : Nat} (op : Move b n m) (hn : 0<n) : 0<m := by
  cases op <;> omega

namespace Test
variable (t : Test) {n k m : Nat} {r : Ribbon}

theorem decode (load : t.board.load=r.load) (pn : 0<n)
    (op : Command) (hit : (t.issue op n).within k) :
    ∃ m i, i<m ∧ Move t.board n m ∧ (t.pending m i).within k := by
  cases op with
  | rise =>
    exact ⟨n+t.board.rise,t.board.rise,by omega,.grow,raised.1 k hit⟩
  | pick =>
    obtain ⟨y,law,paid⟩ := chosen load pn hit
    obtain ⟨m,room,raw,live⟩ := paid.power
    exact ⟨m,_,room,.pay room (raw.symm ▸ law),live⟩

theorem encode (pn : 0<n) (even : 2 ∣ m+t.board.fee) (move : Move t.board n m)
    (win : ∀ i<m, (t.pending m i).succeeds) : ∃ op, (t.issue op n).succeeds := by
  have high := t.board.high
  have fee := t.board.large
  cases move with
  | grow => exact ⟨.rise,raised.2 (win _ (by omega))⟩
  | pay space law =>
    have bought := purchase rfl space (win _ space)
    refine ⟨.pick,?_⟩
    cases law with
    | trade r bill phase =>
      cases r <;> simp only [Ratio.den,Ratio.num] at bill phase
      · refine buy_two (k := (m+t.board.fee)/2) (by omega) (by omega)
          (by omega) (by omega) ?_
        rwa [show 2*((m+t.board.fee)/2)=m+t.board.fee by omega]
      · refine buy_three (k := (m+t.board.fee)/3) (by omega) (by omega)
          (by omega) (by omega) (.inl ?_)
        rwa [show 3*((m+t.board.fee)/3)=m+t.board.fee by omega]
    | half bill phase =>
      refine buy_three (k := (m+t.board.fee)/2) (by omega) (by omega)
        (by omega) (by omega) (.inr ?_)
      rwa [show 2*((m+t.board.fee)/2)=m+t.board.fee by omega]
    | level bill phase =>
      rw [bill] at phase bought
      exact buy_level pn phase bought

end Test
end Planar.Sieve
