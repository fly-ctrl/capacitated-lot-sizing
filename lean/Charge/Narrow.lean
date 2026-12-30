import Charge.Mixed

/-!
When no reachable stock can fill a batch, two residual pieces suffice.
The residual endpoints allow both representations at a wrap.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

variable {q Z f t u b a H : ℝ} {g : ℝ → ℝ} {m k : ℕ}

theorem at_least (hq : 0 < q) (ht : t < q) (hu : 0 ≤ u) (hk : k ≤ m) :
    k ≤ pick q t m (k*q+u) := by
  apply le_min hk
  by_contra! h
  have hl := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
  push_cast at hl
  linarith [mul_le_mul_of_nonneg_right hl hq.le, reached hq t (k*q+u)]

theorem residue_le (hq : 0 < q) (ht : t < q) (hu : 0 ≤ u)
    (hk : k ≤ m) (good : k = m ∨ u ≤ t) : pick q t m (k*q+u) = k := by
  refine le_antisymm ?_ (at_least hq ht hu hk)
  cases good with
  | inl e => rw [e]; exact pick_le _ _ _ _
  | inr h => exact (min_le_right _ _).trans ((loss_le hq _ _ _).mpr (by linarith))

theorem residue_gt (hq : 0 < q) (ht : 0 ≤ t) (hu : u ≤ q)
    (hk : k < m) (bad : t < u) : pick q t m (k*q+u) = k+1 := by
  unfold pick
  refine le_antisymm ((min_le_right _ _).trans ?_) (le_min hk ?_)
  · rw [loss_le hq]
    push_cast
    linarith
  exact Nat.succ_le_of_lt (lt_of_not_ge (by rw [loss_le hq]; linarith))

/-- The exact cost and the predecessor used in the untruncated part. -/
theorem narrow_low (hq : 0 < q) (C : Cut q Z f t g) (hz : Z < q)
    (hu : 0 ≤ u) (hk : k ≤ m) (good : k = m ∨ u ≤ t) :
    batch q f t g m (k*q+u) = k*f+g u ∧ rest q t m (k*q+u) = u := by
  simp only [batch,rest,residue_le hq (C.le.trans_lt hz) hu hk good,add_sub_cancel_left,
    max_eq_right hu,and_self]

/-- Above the affordable residual, the final batch can be partial. -/
theorem narrow_high (hq : 0 < q) (C : Cut q Z f t g) (V : Shape q Z g)
    (hu : u ≤ q) (hk : k < m) (bad : t < u) :
    batch q f t g m (k*q+u) = (k+1:ℕ)*f+g 0 ∧ rest q t m (k*q+u) = 0 := by
  simp only [batch,rest,residue_gt hq C.nn hu hk bad,Nat.cast_add,Nat.cast_one]
  have he : (k:ℝ)*q+u-((k:ℝ)+1)*q ≤ 0 := by linarith
  rw [V.back he,max_eq_left he]
  exact ⟨rfl,rfl⟩

theorem residual_test (V : Shape q Z g) (C : Cut q Z f t g) (hz : Z < q) :
    u ≤ t ↔ u ≤ Z ∧ g u - g 0 ≤ f := by
  have e (h : u ≤ Z) : u ≤ t ↔ g u - g 0 ≤ f := by
    rw [C.classifies h,delta,V.back (show u-q ≤ 0 by linarith)]
  constructor
  · intro h
    exact ⟨h.trans C.le,(e (h.trans C.le)).mp h⟩
  exact fun h => (e h.1).mpr h.2

theorem two_pieces (hb : 0 ≤ b) (hx : b ≤ Z)
    (hz : Z ≤ H) (hh : H < q) (k : ℕ) :
    let x := (k:ℝ)*q+a+b
    (a ≤ a+b ∧ a+b ≤ min q (a+Z) ∧ x = k*q+(a+b)) ∨
    (0 < a+b-q ∧ a+b-q ≤ a+Z-q ∧ a+b-q < a ∧ x = (k+1:ℕ)*q + (a+b-q)) := by
  dsimp only
  rcases le_or_gt (a+b) q with h|h
  · exact .inl ⟨by linarith,le_min h (by linarith),by ring⟩
  right
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by ring⟩

/-- If a small block reaches the high piece, all its marks left of the
    split can be scanned and retired. Strict half-open support matters. -/
theorem gap_retirement {l r : ℝ} (hb : r-l ≤ q-H) (hu : a ≤ r)
    (hl : l ≤ u) (hz : Z ≤ H) (h0 : 0 ≤ u) :
    max 0 (a+Z-q) ≤ u := max_le h0 (by linarith)

end Charge.WW
