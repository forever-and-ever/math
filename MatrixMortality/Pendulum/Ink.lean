import MatrixMortality.Pendulum.Pivot
import MatrixMortality.Pendulum.Coins

/-! # Integral evaluations in the ring of translations -/

namespace MatrixMortality.Echo.Beacon
open RationalBlock
variable (p : Beacon)

@[simp] theorem ofNat_val (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : p.coins):ℚ)=ofNat(n) :=
  map_ofNat p.coins.subtype n

/-- An ordinary wait polynomial evaluated in the localized ring. -/
def ink : List ℕ → p.coins
  | [] => 0
  | n::ns => n+p.rate*ink ns

@[simp] theorem ink_val (ns : List ℕ) : (p.ink ns:ℚ)=value p.r ns := by
  induction ns with
  | nil => simp [ink,value]
  | cons x xs ih => simp [ink,value,ih]

theorem ink_sum (ns : List ℕ) : p.rate-1 ∣ p.ink ns-ns.sum := by
  induction ns with
  | nil => simp [ink]
  | cons x xs ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨p.ink xs+d,?_⟩
    rw [ink,List.sum_cons,Nat.cast_add]
    linear_combination hd

private theorem alt (ns : List ℕ) :
    ∃ c : p.coins, (c:ℚ)=value (-1) ns ∧ 1+p.rate ∣ p.ink ns-c := by
  induction ns with
  | nil => exact ⟨0,by simp [value],by simp [ink]⟩
  | cons x xs ih =>
    obtain ⟨a,eq,d,h⟩ := ih
    refine ⟨x-a,?_,p.ink xs-d,?_⟩
    · simp [value,eq,sub_eq_add_neg]
    · rw [ink]
      linear_combination -h

theorem ink_even {ns : List ℕ} (even : value (-1) ns=0) : 1+p.rate ∣ p.ink ns := by
  obtain ⟨c,eq,h⟩ := p.alt ns
  have same : c=0 := Subtype.ext (eq.trans even)
  rwa [same,sub_zero] at h

/-- Cost of a blank interval, measured relative to the endpoint row. -/
def bill (n : ℕ) := p.ink (p.score 0 (List.replicate n false))

theorem bill_val {n : ℕ} (aligned : p.period∣n) :
    (p.bill n:ℚ)=(1-p.r^(p.b*n))*p.readout p.scale 0 := by
  have ok : p.period∣(List.replicate n false).length := by simpa using aligned
  rw [bill,ink_val,(p.score_cycle p.scale ok).1,List.length_replicate,marks_blank,add_zero]

theorem bill_even (n : ℕ) : 1+p.rate∣p.bill n :=
  p.ink_even (p.score_alternates _ _)

theorem bill_sum (n : ℕ) :
    p.rate-1 ∣ p.bill n - (p.b: p.coins)*(2*p.period*n) := by
  have h := p.ink_sum (p.score 0 (List.replicate n false))
  rw [score_sum,sent_blank,List.length_replicate] at h
  push_cast at h
  exact h

namespace Seed
variable {p} (v : Seed p)

private theorem change :
    ∃ a : p.coins, (a:ℚ)=v.delta ∧ 1+p.rate∣a := by
  let k := p.ink (p.sleeve v.bits)-p.ink v.base
  have val : (k:ℚ)=p.marks p.r v.bits := by
    change (p.ink (p.sleeve v.bits):ℚ)-(p.ink v.base:ℚ)=_
    rw [ink_val,ink_val,base,p.sleeve_cost v.sync,p.sleeve_cost v.blank_sync,blanks,
      List.length_replicate,marks_blank]
    ring
  refine ⟨1-p.rate^2+k,by simp [delta,val],dvd_add ?_ ?_⟩
  · exact ⟨1-p.rate,by ring⟩
  · exact dvd_sub (p.ink_even (by rw [sleeve_value,score_alternates]))
      (p.ink_even (by rw [base,sleeve_value,score_alternates]))

theorem credit : ∃ u : p.coins, v.m = ((1+p.rate)*u:p.coins) := by
  let c := p.ink v.base-p.bill (p.extent v.bits)
  have divides : 1+p.rate∣c :=
    dvd_sub (p.ink_even (by rw [base,sleeve_value,score_alternates])) (p.bill_even _)
  have align : p.period∣p.extent v.bits := v.extended_length ▸ v.extended_sync
  have val : (c:ℚ)=value p.r v.base+(v.X-1)*p.readout p.scale 0 := by
    simp [c,p.bill_val align,X,width]
    ring
  obtain ⟨a,ca,ha⟩ := v.change
  let x := p.rate^p.width v.bits
  have split : 1+p.rate ∣ c+3*(p.rate^2-1)+x*a+x^2*c :=
    dvd_add (dvd_add (dvd_add divides
      (dvd_mul_of_dvd_right ⟨p.rate-1,by ring⟩ _))
      (dvd_mul_of_dvd_right ha _)) (dvd_mul_of_dvd_right divides _)
  obtain ⟨u,eq⟩ := split
  refine ⟨u,?_⟩
  rw [← eq,v.balance]
  norm_num [x,val,ca,X]

end Seed
end MatrixMortality.Echo.Beacon
