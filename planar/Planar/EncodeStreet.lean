import Planar.Settlement

/-!
# Writing a call into the table

Reach an enabled crossing, descend one slot at a time while writing the
key in the middle, then advance to the last row. No bound on the length
of the prefix of counter tests is required.
-/

namespace Planar.Street
open Mortality OneCounter Sieve

variable {x i l c j d s : Nat}

private theorem roadway (x : Nat) (size : l<slots) (row : l%4=0) (col : High c)
    (ridge : last<l → c=input 278) : Site x l c := by
  have bound : 0 < c ∧ c ≤ goal := by
    rcases col with ⟨q,hq,rfl⟩ | ⟨r,q,hq,rfl⟩ | rfl
    · have := input_bound hq; unfold goal; omega
    · have := key_bound r hq; unfold goal; omega
    · decide
  exact ⟨size,bound.1,bound.2,by omega,fun _ => col,fun h => ⟨row,ridge h⟩,
    fun _ h => False.elim (by omega),fun _ h => False.elim (by omega)⟩

theorem high (x : Nat) (slot : l≤last) (row : l%4=0) (col : High c) : Site x l c :=
  roadway x (lt_of_le_of_lt slot (by decide)) row col (fun h => False.elim ((not_lt.mpr slot) h))

private theorem along (e : Bool) (p : Site x l c) (q : Site x j d)
    (eq : if e then l=j+1 ∧ c=d else l=j ∧ d=c+1) :
    program.Step (pack x l c) (pack x j d) :=
  slide_encode e (encode p) (encode q) q eq

private theorem rows (x : Nat) (col : High c) (start : l%4=0) (finish : j%4=0)
    (le : l≤j) (size : j<slots) (ridge : last<j → c=input 278) :
    Reaches program.Step (pack x l c) (pack x j c) := by
  have site {u : Nat} (h : u≤j) (row : u%4=0) : Site x u c :=
    roadway x (lt_of_le_of_lt h size) row col (fun hi => ridge (lt_of_lt_of_le hi h))
  have walk (k : Nat) (endAt : l+4*k≤j) :
      Reaches program.Step (pack x l c) (pack x (l+4*k) c) := by
    induction k with
    | zero => exact .refl _
    | succ k ih =>
      have a := site (by omega : l+4*k≤j) (by omega)
      have b := site endAt (by omega)
      exact .tail (ih (by omega)) (rise_encode (encode a) (encode b) b (.inl ⟨rfl,by omega⟩))
  simpa only [show l+4*((j-l)/4)=j by omega] using walk ((j-l)/4) (by omega)

private theorem editSite (x : Nat) (hi : 8*i+4≤last) (lo : 0 < c) (upper : c≤goal) :
    Site x (8*i+2) c :=
  ⟨lt_of_le_of_lt (by omega : 8*i+2≤last) (by decide),lo,upper,by omega,fun _ => False.elim (by omega),
    fun _ => False.elim (by omega),fun _ _ => False.elim (by omega),fun _ _ => False.elim (by omega)⟩

private theorem writeKey (x : Nat) (hi : 8*i+4≤last) (lo : 0 < c) (le : c≤d) (upper : d≤goal) :
    Reaches program.Step (pack x (8*i+2) c) (pack x (8*i+2) d) := by
  induction d, le using Nat.le_induction with
  | base => exact .refl _
  | succ d h ih =>
    exact .tail (ih (by omega)) (along false
      (editSite x hi (by omega) (by omega)) (editSite x hi (by omega) upper) ⟨rfl,rfl⟩)

private theorem enterSite (gate : Open x i s d) : Site x (8*i+3) (input s) := by
  have hi := gate.bounded
  have b := input_bound gate.small
  refine ⟨lt_of_le_of_lt (by omega : 8*i+3≤last) (by decide),b.1,by unfold goal; omega,by omega,
    fun _ => False.elim (by omega),fun _ => False.elim (by omega),?_,fun _ _ => False.elim (by omega)⟩
  intro j eq
  obtain rfl : j=i := by omega
  exact ⟨s,d,gate,rfl⟩

private theorem leaveSite (gate : Open x i s d) : Site x (8*i+1) d := by
  have hi := gate.bounded
  have b := gate.enabled.bound
  refine ⟨lt_of_le_of_lt (by omega : 8*i+1≤last) (by decide),by omega,b.2.1,by omega,
    fun _ => False.elim (by omega),fun _ => False.elim (by omega),fun _ _ => False.elim (by omega),?_⟩
  intro j eq
  obtain rfl : j=i := by omega
  exact ⟨s,gate⟩

theorem route (hs : s≤278) (h : Request x s d) :
    Reaches program.Step (pack x 0 (input s)) (pack x last d) := by
  let i := lane s d
  have gate : Open x i s d := ⟨rfl,hs,h⟩
  have hi := gate.bounded
  have src : High (input s) := .inl ⟨s,hs,rfl⟩
  have dst : High d := by
    rcases h with ⟨eq,_⟩ | ⟨e,he,r,_,_,_,eq⟩
    · exact .inr (.inr eq)
    · exact .inr (.inl ⟨r,_,(Network.bounds he).2.1,eq⟩)
  have left := input_bound hs
  have right := h.bound
  have small := lt_of_le_of_lt hi (by decide : last<slots)
  have arrival := rows (l := 0) x src rfl (by omega) (by omega) small (by omega)
  have first := along true (high x hi (by omega) src) (enterSite gate) ⟨rfl,rfl⟩
  have second := along true (enterSite gate) (editSite x hi left.1 (by omega)) ⟨rfl,rfl⟩
  have write := writeKey x hi left.1 (by omega) right.2.1
  have third := along true (editSite x hi (by omega) right.2.1) (leaveSite gate) ⟨rfl,rfl⟩
  have fourth := along true (leaveSite gate) (high x (by omega : 8*i≤last) (by omega) dst)
    ⟨rfl,rfl⟩
  have exit := rows (l := 8*i) (j := last) x dst (by omega) rfl (by omega) (by decide) (by omega)
  exact (((((arrival.tail first).tail second).trans write).tail third).tail fourth).trans exit

theorem increment (x : Nat) :
    Reaches program.Step (pack x 0 (input 278)) (pack (x+1) 0 (input 278)) := by
  have col : High (input 278) := .inl ⟨278,le_rfl,rfl⟩
  have endAt := roadway (l := slots-4) x (by decide) (by decide) col (fun _ => rfl)
  have start := high (l := 0) (x+1) (by decide) rfl col
  have walk := rows (l := 0) (j := slots-4) x col rfl (by decide) (by decide) (by decide)
    (fun _ => rfl)
  exact walk.tail (rise_encode (encode endAt) (encode start) start (.inr ⟨rfl,rfl,rfl⟩))

end Planar.Street
