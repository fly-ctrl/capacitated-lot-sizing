import Charge.IntegerMarks

/-! Strict order and exact quotient for mathematical integer residue codes.
No assertion here about hardware evaluation, casts or overflow. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

variable {x y S K : ℝ}

theorem Denom.separation (hx : Denom S x) (hy : Denom S y) (h : x < y) :
    1 ≤ (y-x)*(S*S) := by
  obtain ⟨n,d,dp,ds,hx⟩ := hx
  obtain ⟨m,e,ep,es,hy⟩ := hy
  have he : (y-x)*((d:ℝ)*e) = ((m*d-n*e : ℤ):ℝ) := by
    push_cast
    rw [←hx,←hy]
    ring
  have pos : 0 < (m*d-n*e:ℤ) := by
    rw [← Int.cast_pos (R:=ℝ),← he]
    exact mul_pos (sub_pos.mpr h) (mul_pos dp ep)
  have one : (1:ℝ) ≤ ((m*d-n*e:ℤ):ℝ) := by
    exact_mod_cast (show (1:ℤ) ≤ m*d-n*e by omega)
  rw [←he] at one
  exact one.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul ds es ep.le (dp.le.trans ds)) (sub_nonneg.mpr h.le))

theorem Denom.strict_code (hx : Denom S x) (hy : Denom S y) (h : x < y) (hk : S*S ≤ K) :
    ⌊K*x⌋ < ⌊K*y⌋ := by
  rw [← Int.add_one_le_iff, Int.le_floor]
  push_cast
  have gap := (hx.separation hy h).trans
    (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr h.le))
  linarith [Int.floor_le (K*x)]

theorem Denom.code60 (hx : Denom S x) (hy : Denom S y) (h : x < y)
    (hs : S ≤ 1000000000) : ⌊(2:ℝ)^60*x⌋ < ⌊(2:ℝ)^60*y⌋ := by
  have sn : 0 ≤ S := by
    obtain ⟨_,_,p,u,_⟩ := hx
    exact p.le.trans u
  apply hx.strict_code hy h
  exact (mul_le_mul hs hs sn (sn.trans hs)).trans (by norm_num)

theorem code_quotient (n d k : ℤ) (hd : 0 < d) (he : x * (d:ℝ) = n) :
    ⌊(k:ℝ)*x⌋ = k*n/d := by
  have test : ∀ z : ℤ, z ≤ ⌊(k:ℝ)*x⌋ ↔ z ≤ k*n/d := by
    intro z
    rw [Int.le_floor, Int.le_ediv_iff_mul_le hd, ← Int.cast_le (R:=ℝ) (m:=z*d)]
    push_cast
    rw [←he,←mul_assoc]
    exact (mul_le_mul_iff_left₀ (Int.cast_pos (R:=ℝ) |>.mpr hd)).symm
  exact le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)

end Charge.WW.Mark
