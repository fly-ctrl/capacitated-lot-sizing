import Charge.Batch

/-! Moving the stock origin, clipping and adding a nonnegative linear tilt. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

def tilt (B : ℝ → ℝ) (D a c b : ℝ) :=
  c+B (D+max 0 b)+a*max 0 b

variable {q Z D a c b b' H : ℝ} {B : ℝ → ℝ}

theorem tilt_nonneg (B : ℝ → ℝ) (D a c : ℝ) (h : 0 ≤ b) :
    tilt B D a c b = c+B (D+b)+a*b := by rw [tilt,max_eq_right h]

theorem tilt_neg (B : ℝ → ℝ) (D a c : ℝ) (h : b ≤ 0) :
    tilt B D a c b = c+B D := by simp [tilt,max_eq_left h]

theorem tilt_delta (B : ℝ → ℝ) (D a c : ℝ) (hq : 0 < q) (b : ℝ) :
    delta q (tilt B D a c) b =
      B (D+max 0 b) - B (D+max 0 (b-q)) + a*min q (max 0 b) := by
  have ha : min q (max 0 b) = max 0 b - max 0 (b-q) := by
    rcases le_or_gt b 0 with h|h
    · rw [max_eq_left h,max_eq_left (show b-q ≤ 0 by linarith),min_eq_right hq.le,sub_zero]
    rw [max_eq_right h.le]
    rcases le_or_gt b q with hl|hl
    · rw [min_eq_right hl,max_eq_left (sub_nonpos.mpr hl),sub_zero]
    rw [min_eq_left hl.le,max_eq_right (sub_nonneg.mpr hl.le)]
    ring
  rw [delta,tilt,tilt,ha]
  ring

theorem Shape.shift_delta (V : Shape q Z B) (hq : 0 < q)
    (he : D+max 0 b' ≤ Z) (h : b ≤ b') :
    B (D+max 0 b) - B (D+max 0 (b-q)) ≤ B (D+max 0 b') - B (D+max 0 (b'-q)) := by
  rcases le_or_gt b' q with h'|h'
  · rw [max_eq_left (show b-q ≤ 0 by linarith),max_eq_left (sub_nonpos.mpr h')]
    exact sub_le_sub (V.mono (add_le_add le_rfl (max_le_max_left _ h)) he) le_rfl
  rw [max_eq_right (hq.trans h').le] at he ⊢
  rw [max_eq_right (sub_nonneg.mpr h'.le),← add_sub_assoc]
  rcases le_or_gt b q with hb|hb
  · rw [max_eq_left (sub_nonpos.mpr hb),add_zero]
    have hl := V.mono (show D+max 0 b ≤ D+q from add_le_add le_rfl (max_le hq.le hb))
      (by linarith)
    have hi := V.inc (show D+q ≤ D+b' by linarith) he
    rw [delta,delta,add_sub_cancel_right] at hi
    exact (sub_le_sub hl le_rfl).trans hi
  rw [max_eq_right (hq.trans hb).le,max_eq_right (sub_nonneg.mpr hb.le),← add_sub_assoc]
  exact V.inc (add_le_add le_rfl h) he

theorem Shape.tilt_left (V : Shape q Z B) (ha : 0 ≤ a) {u : ℝ}
    (he : D+max 0 b ≤ Z) (hu : u < tilt B D a c b) :
    ∃ y < b, u < tilt B D a c y := by
  rcases le_or_gt b 0 with hb|hb
  · rw [tilt_neg _ _ _ _ hb] at hu
    exact ⟨b-1,by linarith,by rw [tilt_neg _ _ _ _ (by linarith)]; exact hu⟩
  rw [max_eq_right hb.le] at he
  rw [tilt_nonneg _ _ _ _ hb.le] at hu
  let e := (c+B (D+b)+a*b-u)/2
  have ep : 0 < e := by dsimp [e]; linarith
  obtain ⟨z,hz,hc⟩ := V.left he (show B (D+b)-e < B (D+b) by linarith)
  have ew : 0 < e/(a+1) := div_pos ep (by linarith)
  let y := max 0 (max (z-D) (b-e/(a+1)))
  have hy : y < b := max_lt hb (max_lt (by linarith) (by linarith))
  have low : 0 ≤ y := le_max_left _ _
  have f1 : z-D ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
  have f2 : b-e/(a+1) ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hi := V.mono (show z ≤ D+y by linarith) (by linarith)
  have hc' : b-y ≤ e/(a+1) := by linarith
  rw [le_div_iff₀ (by linarith : 0 < a+1)] at hc'
  refine ⟨y,hy,?_⟩
  rw [tilt_nonneg _ _ _ _ low]
  dsimp [e] at *
  linarith

theorem Shape.tilt (V : Shape q Z B) (hq : 0 < q) (ha : 0 ≤ a) (c : ℝ)
    (hH : 0 ≤ H) (he : D+H ≤ Z) : Shape q H (WW.tilt B D a c) where
  pos := hH
  back := by
    intro x hx
    rw [tilt_neg _ _ _ _ hx,tilt_neg _ _ _ _ le_rfl]
  mono := by
    intro x y h hl
    have hh := max_le_max_left (0:ℝ) h
    have hd := V.mono (add_le_add (le_refl D) hh)
      ((add_le_add (le_refl D) (max_le hH hl)).trans he)
    exact add_le_add (add_le_add le_rfl hd) (mul_le_mul_of_nonneg_left hh ha)
  left := by
    intro x u hx hu
    exact V.tilt_left ha ((add_le_add le_rfl (max_le hH hx)).trans he) hu
  inc := by
    intro x y h hy
    rw [tilt_delta _ _ _ _ hq,tilt_delta _ _ _ _ hq]
    exact add_le_add (V.shift_delta hq ((add_le_add le_rfl (max_le hH hy)).trans he) h)
      (mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _ h)) ha)

end Charge.WW
