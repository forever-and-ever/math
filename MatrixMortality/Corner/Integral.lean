import MatrixMortality.Corner.Readout
import MatrixMortality.Corner.Controls
import MatrixMortality.EffectiveDigits
import MatrixMortality.EffectiveMatrix

/-! # Effective triangular controls for a variable firing table -/

namespace MatrixMortality.Echo
open RationalBlock

private theorem digit_sum (s : Scale) (f : ℕ → ℕ) (j n : ℕ) :
    s.window f j n=value s.r ((List.range n).map (fun i => f (j+i))) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [Scale.window,ih,List.range_succ_eq_map,List.map_cons,value,List.map_map]
    simp [Function.comp_def,add_assoc,add_comm 1]

namespace Wired

variable {α : Type} [Primcodable α]

private theorem power {p q n : α → ℕ} (hp : Primrec p) (hq : Primrec q) (hn : Primrec n) :
    ∃ a : EffectiveFraction α, ∀ x, a.value x=(p x/(q x:ℚ))^n x := by
  let top := EffectiveFraction.ofNatFunction _ (Primrec.nat_pow.comp hp hn)
  let bot := EffectiveFraction.ofNatFunction _ (Primrec.nat_pow.comp hq hn)
  exact ⟨top/bot,fun x => by simp [top,bot,div_pow]⟩

variable {p : α → Beacon} (wire : Wired p)
include wire

/-- The two controls are given by certified arithmetic expressions. -/
theorem chart :
    ∃ f : Bool → Square (Fin 3) (EffectiveFraction α), ∀ x,
      EffectiveMatrix.value f x=(p x).corner := by
  let q := fun x => (p x).denom
  have hq : Primrec q := wire.denominator
  have hp := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hq)
  obtain ⟨a,ha⟩ := variableSpelling hp hq (fun x => (p x).denom_pos) wire.digits
  obtain ⟨z,hz⟩ := power hp hq wire.period
  obtain ⟨y,hy⟩ := power hp hq wire.b
  obtain ⟨x,hx⟩ := power hp hq wire.h
  let r := EffectiveFraction.ofNatFunction _ hp / EffectiveFraction.ofNatFunction _ hq
  let b := EffectiveFraction.ofNatFunction _ wire.b
  let weight := b*(x+x*r)
  let sight := a/(1-z)-weight/y
  let horizon := b*(x*r)/(1-y)+b+weight*(1+y)/(z*y)
  refine ⟨Beacon.pairForm r b sight horizon z,fun v => ?_⟩
  have base : r.value v=(p v).scale.r := by simp [r,q,Beacon.radix]
  have num : a.value v=(p v).scale.window (p v).program (p v).b (p v).periodSize := by
    rw [digit_sum,ha,Beacon.radix]
  have see : sight.value v=(p v).sight := by
    simp only [sight,weight,b,EffectiveFraction.value_div_notation,
      EffectiveFraction.value_sub_notation,EffectiveFraction.value_add_notation,
      EffectiveFraction.value_mul_notation,EffectiveFraction.value_one,
      EffectiveFraction.value_ofNatFunction,base,num,hx,hy,hz,Beacon.sight,Beacon.readout,
      Beacon.drum,Scale.periodic,Beacon.weight,Beacon.radix,one_mul,add_zero,pow_succ]
    rfl
  have far : horizon.value v=(p v).horizon := by
    simp [horizon,b,weight,base,hx,hy,hz,Beacon.horizon,Beacon.weight,Beacon.bias,
      Beacon.radix,pow_add,pow_succ]
    rfl
  have tall : z.value v=(p v).scale.r^(p v).periodSize := by rw [hz,Beacon.radix]
  funext l i j
  cases l <;> fin_cases i <;> fin_cases j <;>
    simp [EffectiveMatrix.value,Beacon.corner,Beacon.pairForm,see,far,tall,base,b]

end Wired
end MatrixMortality.Echo
