import Planar.Arithmetic

namespace Planar.Network
open Mortality Mortality.Compiler FixedAllocation Tape Address
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- An admitted word with a live run to the designated unary boundary. -/
structure Trace (w : List Atom) (s : Vec2) (goal : Nat) : Prop where
  ok : ∀ x ∈ w, Admitted x
  live : Live (expand w) s (point root goal goal)

theorem Trace.head {x : Atom} {w : List Atom} {s : Vec2} {g : Nat} (p : Trace (x::w) s g) :
    Admitted x := p.ok _ List.mem_cons_self

theorem Trace.peel {x : Atom} {w : List Atom} {s t : Vec2} {g : Nat} (p : Trace (x::w) s g)
    (act : SameLine (play x.word s) t) (nz : t.Nonzero) : Trace w t g :=
  ⟨fun a ha => p.ok a (List.mem_cons_of_mem _ ha), p.live.rest (b := x.word) (r := expand w) act nz⟩

theorem Trace.where {x : Atom} {w : List Atom} {q z n g : Nat}
    (p : Trace (x::w) (point q z n) g) (bound : q < totalPhaseCount) : zone q = x.zone :=
  head_zone bound p.head p.live.inside

theorem Trace.empty_zone {q z n g : Nat} (p : Trace [] (point q z n) g) (bound : q<totalPhaseCount) :
    zone q=.ready := by
  have eq := ((tagged q z n).unique codingPrime_isPrime codingPrime_phase_bound bound
    (by decide : root<totalPhaseCount) (tagged root g g) p.live.action).1
  rw [eq]; decide

theorem input_bound (k : Core) : input k<totalPhaseCount := by cases k <;> decide

theorem jump_action {e : OneCounter.Edge Nat} {j z n : Nat} {v : Vec2} {r : Block}
    (hq : scan (modulus e.instruction) < totalPhaseCount)
    (h : Live ((Atom.jump e j).word ++ r) (point (scan (modulus e.instruction)) z n) v) :
    z=exitZeros e.source j ∧ skip e≤n ∧
    SameLine (play (Atom.jump e j).word (point (scan (modulus e.instruction)) z n))
      (point (input (core e.instruction)) (n-skip e) (n-skip e)) := by
  let q := scan (modulus e.instruction)
  let t := input (core e.instruction)
  let k := exitZeros e.source j
  let zs := List.replicate k (letter q q 0 0 0)
  let sh := List.replicate (skip e) (letter t t 0 1 (-1))
  have path : Live (zs ++ (letter q t 1 0 0 :: (sh ++ r))) (point q z n) v := by
    simpa only [Atom.word, List.append_assoc, List.cons_append, List.nil_append] using h
  have count := zeros q z n k hq
  have le := count.2 path.prefix
  have mid := path.rest (count.1 le) (point_nz _ _ _)
  have digitEq := (match_tag (l := letter q t 1 0 0) hq hq (by simp [letter,ReservedDigit]) mid.inside).2
  have eq : z=k := by cases hzk : z-k <;> simp [digit,hzk,letter] at digitEq ; omega
  have atMarker : z-k=0 := by omega
  rw [atMarker] at mid
  have markerPath : Live ([letter q t 1 0 0] ++ (sh++r)) (point q 0 n) v := mid
  have after := markerPath.rest (marker q t n) (point_nz _ _ _)
  have lowers := shifts t n (skip e) (input_bound _)
  have enough := lowers.2 after.prefix
  refine ⟨eq, enough, ?_⟩
  have first : SameLine (play zs (point q z n)) (point q 0 n) := atMarker ▸ count.1 le
  exact physicalWordAction_append_sameLine _ _ _
    (physicalWordAction_append_sameLine _ _ [letter q t 1 0 0] first (marker q t n)) (lowers.1 enough)

/-- Decoded selector, including its edge and unconsumed continuation. -/
structure Selection (d z n : Nat) (restLength : Nat) (g : Nat) where
  /-- Selected program edge. -/
  e : OneCounter.Edge Nat
  /-- Allowed residue used by the exit. -/
  j : Nat
  /-- Number of complete scanner turns. -/
  cycles : Nat
  edge : e ∈ OneCounter.fixedProgram.edges
  residue : j ∈ residues e.instruction
  mode : modulus e.instruction=d
  zeros : z=cycles*(d*stride)+exitZeros e.source j
  enough : skip e ≤ n
  /-- Unconsumed generator word. -/
  rest : List Atom
  shorter : rest.length < restLength
  path : Trace rest (point (input (core e.instruction)) (n-skip e) (n-skip e)) g

theorem scan_parse {d z n g : Nat} (hd : d ∈ [1,2,3]) {w : List Atom}
    (p : Trace w (point (scan d) z n) g) : Nonempty (Selection d z n w.length g) := by
  induction w generalizing z with
  | nil =>
    have h := p.empty_zone (scanFacts hd).2.1
    rw [(scanFacts hd).1] at h; contradiction
  | cons x xs ih =>
    have place := p.where (scanFacts hd).2.1
    rw [(scanFacts hd).1] at place
    cases x <;> simp [Atom.zone] at place
    case turn d' =>
      subst d'
      let k := d*stride
      have h := zeros (scan d) z n k (scanFacts hd).2.1
      have prefixSafe := (show Live ((Atom.turn d).word ++ expand xs) _ _ from p.live).prefix
      have le := h.2 prefixSafe
      obtain ⟨s⟩ := ih (p.peel (h.1 le) (point_nz _ _ _))
      refine ⟨{s with cycles := s.cycles+1, zeros := ?_, shorter := by have := s.shorter; simp; omega}⟩
      have hz := s.zeros
      change z-k = s.cycles*k + exitZeros s.e.source s.j at hz
      change z=(s.cycles+1)*k + _
      rw [Nat.succ_mul]; omega
    case jump e j =>
      have ok := p.head
      cases ok with | jump he hj =>
        obtain ⟨zEq,enough,act⟩ := jump_action (place ▸ (scanFacts hd).2.1)
          (place ▸ p.live)
        exact ⟨⟨e,j,0,he,hj,place.symm,by simpa using zEq,enough,xs,by simp,
          p.peel (place ▸ act) (point_nz _ _ _)⟩⟩

end Planar.Network
