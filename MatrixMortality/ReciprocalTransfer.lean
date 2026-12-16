import MatrixMortality.ReciprocalAddress

/-!
# An exact transfer from local tests to positive products

All padding is existential. The program checks no relation between
the lengths of any two of its four blocks.
-/

namespace MatrixMortality.Reciprocal

open Mask

namespace Layout

variable (b : Layout) {a : ℕ}

private theorem recover (pos : 0 < a) (hit : factors b.left b.right (b.e*a)) : b.tiled a := by
  obtain ⟨t,Z,k,⟨s,w,c,phase,step,nonempty,first,legal,plus,form⟩,
    ⟨p,r,x,h,row,bit,high,data⟩,_,prod⟩ := hit
  obtain ⟨v,permit,copy,ref⟩ := b.blank_tail legal
  obtain ⟨t₀, mark⟩ := b.address s plus
  have eq : trial (b.e*s.a) t₀ = trial (b.e*a) t := by exact_mod_cast mark.trans form.symm
  have label := Nat.eq_of_mul_eq_mul_left b.bits (trial_unique eq)
  obtain ⟨i, lt, far⟩ := b.terminal row
  have live := b.alive row 0 (by omega)
  have start : (v 0).value ≠ 0 := by rwa [copy _ nonempty]
  have len : b.e*(r+p) ≤ k := by
    have large := Nat.le_mul_of_pos_left Z (trial_odd (mul_pos b.bits pos) t).pos
    rw [B, ← pow_mul] at high
    have small : (2:ℕ)^(b.e*(r+p)) ≤ Z := by exact_mod_cast high
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega) |>.le
  have div : b.B^(r+p) ∣ (trial (b.e*a) t : ℤ)*Z + 1 := by
    rw [B, ← pow_mul]
    have same : (trial (b.e*a) t : ℤ)*Z + 1 = 2^k := by exact_mod_cast prod
    rw [same]
    exact pow_dvd_pow _ len
  rw [form] at div
  have final : ∃ j < p, (v j).value ≠ code (x j) := ⟨i,lt,far _ (permit i)⟩
  have parsed := (s.reader phase step b.big live start final (b.tiles row)
    (fun j _ => b.valid (permit j)) bit data (ref _) (b.budget row bit permit start)).mp div
  obtain ⟨_,room,aligned,join,_,seen⟩ := parsed
  exact ⟨s,p,x,label,phase,step,aligned,join,room,row,fun j hj => seen j hj ▸ permit j⟩

private theorem supply {A : ℕ} {l : ℕ} {y : Tape} (odd : Odd A)
    (div : b.B^l ∣ (A:ℤ)*read b.B y l + 1) :
    ∃ Z k : ℕ, b.B^l ≤ Z ∧ Trace b.B l Z y ∧ Odd Z ∧ A*Z+1 = 2^k := by
  obtain ⟨Z,k,lo,z,eq⟩ := extend odd (b.e*l)
  have co : IsCoprime b.B A := by
    obtain ⟨v, ev⟩ := odd
    rw [B, ev]
    push_cast
    exact IsCoprime.pow_left ⟨-(v:ℤ), 1, by ring⟩
  have hi : b.B^l ≤ Z := by
    rw [B, ← pow_mul]
    exact_mod_cast lo
  have len : b.e*l ≤ k := by
    have := Nat.le_mul_of_pos_left Z odd.pos
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (show 2^(b.e*l) < 2^k by omega)).le
  have bigger : b.B^l ∣ (A:ℤ)*Z + 1 := by
    rw [B, ← pow_mul, show (A:ℤ)*Z + 1 = 2^k by exact_mod_cast eq]
    exact pow_dvd_pow _ len
  refine ⟨Z,k,hi,Trace.of_modEq ?_,z,eq⟩
  rw [Int.modEq_iff_dvd]
  refine co.pow_left.dvd_of_dvd_mul_left ?_
  rw [mul_sub]
  simpa using dvd_sub div bigger

private theorem produce (pos : 0 < a) (grid : b.tiled a) : factors b.left b.right (b.e*a) := by
  obtain ⟨s,p,x,rfl,phase,step,aligned,join,room,row,legal⟩ := grid
  obtain ⟨w,view,rule,plus⟩ := b.capstone s legal
  obtain ⟨v,permit,copy,ref⟩ := b.blank_tail rule
  obtain ⟨t, form⟩ := b.address s plus
  obtain ⟨h,bit,clock⟩ := s.clock aligned join (s.m+p)
  obtain ⟨i,lt,far⟩ := b.terminal row
  have start : (w 0).value ≠ 0 := by rw [view 0 (by omega)]; exact b.live row s
  have live : (v 0).value ≠ 0 := by rwa [copy 0 (by omega)]
  have last : ∃ j < p, (v j).value ≠ code (x j) := ⟨i,lt,far _ (permit i)⟩
  let y := strip b.D s.m x h
  have data : Trace b.B (s.m+p) (read b.B y (s.m+p)) y := Trace.of_modEq (Int.ModEq.refl _)
  have div : b.B^(s.m+p) ∣ (trial (b.e*s.a) t : ℤ)*read b.B y (s.m+p) + 1 := by
    rw [form]
    refine (s.reader phase step b.big (b.alive row 0 (by omega)) live last (b.tiles row)
      (fun j _ => b.valid (permit j)) bit data (ref _) (b.budget row bit permit live)).mpr ?_
    exact ⟨rfl, room, aligned, join, clock, fun j hj => (copy j (by omega)).trans (view j hj)⟩
  obtain ⟨Z,k,hi,trace,z,eq⟩ := b.supply (trial_odd (mul_pos b.bits pos) t) div
  exact ⟨t,Z,k,⟨s,w,_,phase,step,by omega,start,rule,plus,form⟩,
    ⟨p,s.m,x,h,row,bit,hi,trace⟩,z,eq⟩

theorem mersenne (pos : 0 < a) : factors b.left b.right (b.e*a) ↔ b.tiled a :=
  ⟨b.recover pos, b.produce pos⟩

theorem transfer (pos : 0 < a) :
    (∃ w, program b.left b.right w ∧ hits (b.e*a) w) ↔ b.tiled a :=
  (incidence _ _ (mul_pos b.bits pos)).trans (b.mersenne pos)

end Layout

end MatrixMortality.Reciprocal
