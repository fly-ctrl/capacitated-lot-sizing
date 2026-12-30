import Charge.Narrow

/-!
Nonconvex batch quotes in narrow storage. No hypothesis on differences
of consecutive increments is used. The theorem compares actual production
against every prior inventory y, not only a list of candidate batches.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

def lowerPiece (Z : ℝ) (g : ℝ → ℝ) (P : ℕ → ℝ) (m k : ℕ) (u : ℝ) :=
  u ≤ Z ∧ (k = m ∨ g u - g 0 ≤ P (k+1) - P k)

def prior (Z : ℝ) (g : ℝ → ℝ) (P : ℕ → ℝ) (m k : ℕ) (u : ℝ) :=
  if u ≤ Z then
    if k = m then u else if g u - g 0 ≤ P (k+1) - P k then u else 0
  else 0

theorem prior_cases (Z : ℝ) (g : ℝ → ℝ) (P : ℕ → ℝ) (m k : ℕ) (u : ℝ) :
    (lowerPiece Z g P m k u ∧ prior Z g P m k u = u) ∨
    (¬lowerPiece Z g P m k u ∧ prior Z g P m k u = 0) := by
  unfold lowerPiece prior
  split
  next hz =>
    split
    next he => exact .inl ⟨⟨hz,.inl he⟩,rfl⟩
    next he =>
      split
      next hc => exact .inl ⟨⟨hz,.inr hc⟩,rfl⟩
      next hc => exact .inr ⟨fun h => h.2.elim he hc,rfl⟩
  next hz => exact .inr ⟨fun h => hz h.1,rfl⟩

variable {q Z u y x : ℝ} {P : ℕ → ℝ} {g : ℝ → ℝ} {m k j : ℕ}

theorem lower_batch (hq : 0 < q) (hz : Z < q) (hu : 0 ≤ u)
    (he : x = k*q+u) (hy : y ≤ Z) (hl : x-y ≤ j*q) : k ≤ j := by
  by_contra! h
  have hc := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
  push_cast at hc
  linarith [mul_le_mul_of_nonneg_right hc hq.le]

theorem price_minimum (hq : 0 < q) (h0 : 0 ≤ Z) (hz : Z < q)
    (hu : 0 ≤ u) (hq' : u ≤ q) (he : x = k*q+u) (hx : x ≤ Z+m*q)
    (hP : Monotone P) (hg : ∀ a b, 0 ≤ a → a ≤ b → b ≤ Z → g a ≤ g b) :
    let r := prior Z g P m k u
    0 ≤ r ∧ r ≤ Z ∧ 0 ≤ x-r ∧ x-r ≤ m*q ∧
    ∀ y, 0 ≤ y → y ≤ Z → 0 ≤ x-y → x-y ≤ m*q →
      P (loss q 0 (x-r)) + g r ≤ P (loss q 0 (x-y)) + g y := by
  have hk : k ≤ m := lower_batch hq hz hu he le_rfl (by linarith : x-Z ≤ m*q)
  have ha : 0 ≤ (k:ℝ)*q := mul_nonneg (Nat.cast_nonneg _) hq.le
  have hb := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hk) hq.le
  dsimp only
  rcases prior_cases Z g P m k u with ⟨hc,hr⟩|⟨hc,hr⟩
  · rw [hr]
    refine ⟨hu,hc.1,by linarith,by linarith,?_⟩
    intro y hy hy' _ hv
    let j := loss q 0 (x-y)
    have hj : j ≤ m := (loss_le hq _ _ _).mpr (by linarith)
    have hs : x-y ≤ j*q := by simpa [j] using reached hq 0 (x-y)
    have ht := lower_batch hq hz hu he hy' hs
    have ho := hP ((loss_le hq 0 (x-u) k).mpr (by linarith))
    change _ ≤ P j + g y
    rcases eq_or_lt_of_le ht with hj'|hj'
    · rw [← hj'] at hs ⊢
      exact add_le_add ho (hg _ _ hu (by linarith) hy')
    have hd := hc.2.resolve_left (ne_of_lt (hj'.trans_le hj))
    linarith [hg _ _ le_rfl hy hy',hP (show k+1 ≤ j from hj')]
  rw [hr,sub_zero]
  have hm : k < m := by
    apply lt_of_le_of_ne hk
    intro h
    apply hc
    rw [h] at he ⊢
    exact ⟨by linarith,.inl rfl⟩
  have h1 : x ≤ ((k+1:ℕ):ℝ)*q := by push_cast; linarith
  have h2 := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (show k+1 ≤ m from hm)) hq.le
  refine ⟨le_rfl,h0,by linarith,by linarith,?_⟩
  intro y hy hy' _ hv
  let j := loss q 0 (x-y)
  have hs : x-y ≤ j*q := by simpa [j] using reached hq 0 (x-y)
  have ht := lower_batch hq hz hu he hy' hs
  have ho := hP ((loss_le hq 0 x (k+1)).mpr (by linarith))
  change _ ≤ P j + g y
  rcases eq_or_lt_of_le ht with hj'|hj'
  · rw [← hj'] at hs ⊢
    have h3 : u ≤ y := by linarith
    have hs' : ¬ g u - g 0 ≤ P (k+1) - P k :=
      fun h => hc ⟨h3.trans hy',.inr h⟩
    linarith [hg _ _ hu h3 hy']
  exact add_le_add (ho.trans (hP hj')) (hg _ _ le_rfl hy hy')

end Charge.WW
