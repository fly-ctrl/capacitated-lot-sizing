import Charge.QuoteStep

/-! Inductive closure for arbitrary nondecreasing batch quotes when every
    reachable stock interval is shorter than the common batch size. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Quote

variable {q Z x y a b D H u c : ℝ} {m : ℕ} {g : ℝ → ℝ} {P : ℕ → ℝ}

theorem mono (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hx : 0 ≤ x) (h : x ≤ y) (he : y ≤ Z+m*q) :
    cost q Z m g P x ≤ cost q Z m g P y := by
  obtain ⟨j,hj,hz',hj'⟩ := realized hq V hz hp (hx.trans h) he
  rw [hj']
  exact (permission hq V hz hp hx (h.trans he) hj (by linarith)).trans
    (add_le_add le_rfl (V.mono (by linarith) hz'))

/-- Simultaneous left neighborhoods for the finitely many permissions.
    A permission unreachable at x stays unreachable sufficiently near x. -/
theorem neighborhoods (V : Shape q Z g)
    (h : ∀ j ≤ m, x-j*q ≤ Z → u < P j + g (x-j*q)) :
    ∃ l < x, ∀ j ≤ m, ∀ y, l ≤ y → y ≤ x → y-j*q ≤ Z → u < P j + g (y-j*q) := by
  have one : ∀ j ≤ m, ∃ l < x, ∀ y, l ≤ y → y ≤ x → y-j*q ≤ Z → u < P j + g (y-j*q) := by
    intro j hj
    rcases le_or_gt (x-j*q) Z with hl|hl
    · obtain ⟨z,hz,hu⟩ := V.left hl (show u - P j < g (x-j*q) by linarith [h j hj hl])
      refine ⟨z+j*q,by linarith,?_⟩
      intro y hy _ hh
      linarith [V.mono (show z ≤ y-j*q by linarith) hh]
    refine ⟨(x+Z+j*q)/2,by linarith,?_⟩
    intro y hy _ hh
    linarith
  clear h
  induction m with
  | zero =>
    obtain ⟨l,hl,w⟩ := one 0 le_rfl
    refine ⟨l,hl,?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact w
  | succ m ih =>
    obtain ⟨l,hl,w⟩ := ih (fun j hj => one j (by omega))
    obtain ⟨r,hr,w'⟩ := one (m+1) le_rfl
    refine ⟨max l r,max_lt hl hr,?_⟩
    intro j hj y hy
    rcases eq_or_lt_of_le hj with e|e
    · rw [e]
      exact w' y ((le_max_right _ _).trans hy)
    exact w j (by omega) y ((le_max_left _ _).trans hy)

theorem left (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hx : 0 < x) (he : x ≤ Z+m*q) (hu : u < cost q Z m g P x) :
    ∃ l < x, 0 ≤ l ∧ u < cost q Z m g P l := by
  obtain ⟨l,hl,h⟩ := neighborhoods (P := P) (x := x) (m := m) (u := u) V
    (fun _ hj hh => hu.trans_le (permission hq V hz hp hx.le he hj hh))
  have hi := max_lt hx hl
  have lo : 0 ≤ max 0 l := le_max_left _ _
  obtain ⟨j,hj,he',hh⟩ := realized hq V hz hp lo (hi.le.trans he)
  exact ⟨_,hi,lo,by rw [hh]; exact h j hj _ (le_max_right _ _) hi.le he'⟩

theorem left_tilt (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (he : D + max 0 b ≤ Z+m*q) (hu : u < tilt (cost q Z m g P) D a c b) :
    ∃ y < b, u < tilt (cost q Z m g P) D a c y := by
  rcases le_or_gt b 0 with hb|hb
  · rw [tilt_neg _ _ _ _ hb] at hu
    exact ⟨b-1,by linarith,by rw [tilt_neg _ _ _ _ (by linarith)]; exact hu⟩
  rw [max_eq_right hb.le] at he
  rw [tilt_nonneg _ _ _ _ hb.le] at hu
  let e := (c+cost q Z m g P (D+b)+a*b-u)/2
  have ep : 0 < e := by dsimp [e]; linarith
  obtain ⟨z,hz',hpz,hc⟩ := left hq V hz hp (by linarith : 0 < D+b) he
    (show cost q Z m g P (D+b)-e < cost q Z m g P (D+b) by linarith)
  have ew : 0 < e/(a+1) := div_pos ep (by linarith)
  let y := max 0 (max (z-D) (b-e/(a+1)))
  have hy : y < b := max_lt hb (max_lt (by linarith) (by linarith))
  have low : 0 ≤ y := le_max_left _ _
  have f1 : z-D ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
  have f2 : b-e/(a+1) ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hi := mono hq V hz hp hpz (show z ≤ D+y by linarith) (by linarith : D+y ≤ Z+m*q)
  have hc' : b-y ≤ e/(a+1) := by linarith
  rw [le_div_iff₀ (by linarith : 0 < a+1)] at hc'
  refine ⟨y,hy,?_⟩
  rw [tilt_nonneg _ _ _ _ low]
  dsimp [e] at *
  linarith

theorem shape (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hd : 0 ≤ D) (ha : 0 ≤ a) (c : ℝ)
    (hH : 0 ≤ H) (hn : H < q) (he : D+H ≤ Z+m*q) :
    Shape q H (tilt (cost q Z m g P) D a c) := by
  have back : ∀ x ≤ (0:ℝ), tilt (cost q Z m g P) D a c x =
      tilt (cost q Z m g P) D a c 0 := by
    intro x hx
    rw [tilt_neg _ _ _ _ hx,tilt_neg _ _ _ _ le_rfl]
  have inc : ∀ x y, x ≤ y → y ≤ H →
      tilt (cost q Z m g P) D a c x ≤ tilt (cost q Z m g P) D a c y := by
    intro x y h hy
    have h' := max_le_max_left (0:ℝ) h
    have aux := mono hq V hz hp (add_nonneg hd (le_max_left 0 x)) (add_le_add le_rfl h')
      ((add_le_add le_rfl (max_le hH hy)).trans he)
    exact add_le_add (add_le_add le_rfl aux) (mul_le_mul_of_nonneg_left h' ha)
  refine ⟨hH,fun {_} h => back _ h,fun {_ _} => inc _ _,?_,?_⟩
  · intro x u hx hu
    exact left_tilt hq V hz hp hd ha ((add_le_add le_rfl (max_le hH hx)).trans he) hu
  intro x y h hy
  rw [delta,delta,back (x-q) (by linarith),back (y-q) (by linarith)]
  exact sub_le_sub (inc _ _ h hy) le_rfl

end Charge.WW.Quote
