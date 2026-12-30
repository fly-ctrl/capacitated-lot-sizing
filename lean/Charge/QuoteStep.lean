import Charge.Prices

/-! A three-query description of every Bellman candidate actually used
    in narrow storage. The reference law is the bill for physical production.
    Thresholds are abstract weak cutoffs, independent of packed storage. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Quote

def index (q x : ℝ) := ⌊x/q⌋₊
def residue (q x : ℝ) := x-index q x*q
def choose (q Z : ℝ) (m : ℕ) (g : ℝ → ℝ) (P : ℕ → ℝ) (x : ℝ) :=
  prior Z g P m (index q x) (residue q x)

def cost (q Z : ℝ) (m : ℕ) (g : ℝ → ℝ) (P : ℕ → ℝ) (x : ℝ) :=
  let y := choose q Z m g P x
  P (loss q 0 (x-y)) + g y

variable {q Z x y a b D H : ℝ} {m k j : ℕ} {g : ℝ → ℝ} {P : ℕ → ℝ}

theorem grid (hq : 0 < q) (hx : 0 ≤ x) :
    index q x*q ≤ x ∧ x < (index q x+1:ℝ)*q := by
  exact ⟨(le_div_iff₀ hq).mp (Nat.floor_le (div_nonneg hx hq.le)),
         (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)⟩

theorem unit_residue (hq : 0 < q) (hx : 0 ≤ x) :
    0 ≤ residue q x ∧ residue q x < q ∧ x = index q x*q + residue q x := by
  obtain ⟨hl,hr⟩ := grid hq hx
  unfold residue
  exact ⟨by linarith, by linarith, by ring⟩

theorem in_range (hq : 0 < q) (hZ : Z < q) (hx : 0 ≤ x) (he : x ≤ Z+m*q) :
    index q x ≤ m := by
  have h := unit_residue hq hx
  exact lower_batch hq hZ h.1 h.2.2 le_rfl (by linarith : x-Z ≤ m*q)

theorem window (hq : 0 < q) (hd : 0 ≤ D) (hb : 0 ≤ b) (hs : b < q) :
    index q D ≤ index q (D+b) ∧ index q (D+b) ≤ index q D+1 := by
  refine ⟨Nat.floor_mono (div_le_div_of_nonneg_right (by linarith : D ≤ D+b) hq.le),?_⟩
  by_contra! hn
  have h := Nat.cast_le (α := ℝ) |>.mpr hn
  push_cast at h
  have hh := mul_le_mul_of_nonneg_right h hq.le
  linarith [(grid hq hd).2, (grid hq (add_nonneg hd hb)).1]

theorem physical (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hx : 0 ≤ x) (he : x ≤ Z+m*q) :
    let r := choose q Z m g P x
    0 ≤ r ∧ r ≤ Z ∧ 0 ≤ x-r ∧ x-r ≤ m*q ∧
    ∀ y, 0 ≤ y → y ≤ Z → 0 ≤ x-y → x-y ≤ m*q →
      cost q Z m g P x ≤ P (loss q 0 (x-y)) + g y := by
  obtain ⟨h1,h2,h3⟩ := unit_residue hq hx
  exact price_minimum hq V.pos hz h1 h2.le h3 he hp (fun _ _ _ i l => V.mono i l)

theorem permission (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hx : 0 ≤ x) (he : x ≤ Z+m*q)
    (hj : j ≤ m) (hs : x-j*q ≤ Z) :
    cost q Z m g P x ≤ P j + g (x-j*q) := by
  let z := max 0 (x-j*q)
  have h1 : 0 ≤ z := le_max_left _ _
  have h2 : z ≤ Z := max_le V.pos hs
  have h3 : z ≤ x := max_le hx (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hq.le))
  have h4 : x-z ≤ j*q := by linarith [show x-j*q ≤ z from le_max_right _ _]
  have h5 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) hq.le
  have h6 := (physical hq V hz hp hx he).2.2.2.2 z h1 h2 (sub_nonneg.mpr h3) (h4.trans h5)
  have h7 : g z = g (x-j*q) := by
    dsimp only [z]
    rcases le_total 0 (x-j*q) with h|h
    · rw [max_eq_right h]
    rw [max_eq_left h,V.back h]
  rw [h7] at h6
  exact h6.trans (add_le_add (hp ((loss_le hq _ _ _).mpr (by linarith))) le_rfl)

theorem realized (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hx : 0 ≤ x) (he : x ≤ Z+m*q) :
    ∃ j ≤ m, x-j*q ≤ Z ∧ cost q Z m g P x = P j + g (x-j*q) := by
  let z := choose q Z m g P x
  let j := loss q 0 (x-z)
  obtain ⟨h1,h2,_,h4,_⟩ := physical hq V hz hp hx he
  have hj : j ≤ m := (loss_le hq _ _ _).mpr (by simpa only [zero_add] using h4)
  have ha : x-j*q ≤ z := by linarith [show x-z ≤ 0 + j*q from reached hq 0 (x-z)]
  refine ⟨j,hj,ha.trans h2,le_antisymm (permission hq V hz hp hx he hj (ha.trans h2)) ?_⟩
  exact add_le_add le_rfl (V.mono ha h2)

structure Three where
  k : ℕ
  a : ℝ
  b : ℝ
  c : ℝ

def sample (q D : ℝ) (m : ℕ) (P : ℕ → ℝ) : Three :=
  let k := index q D
  ⟨k, P (min k m), P (min (k+1) m), P (min (k+2) m)⟩

def Three.read (C : Three) (j : ℕ) : ℝ :=
  if j ≤ C.k then C.a else if j = C.k+1 then C.b else C.c

theorem read_exact (q D : ℝ) (m j : ℕ) (P : ℕ → ℝ)
    (h1 : index q D ≤ j) (h2 : j ≤ index q D+2) (h3 : j ≤ m) :
    (sample q D m P).read j = P j := by
  dsimp only [sample,Three.read]
  split
  · have hi : index q D = j := by omega
    rw [hi,min_eq_left h3]
  split
  · next he => rw [← he,min_eq_left h3]
  have hi : index q D+2 = j := by omega
  rw [hi,min_eq_left h3]

structure Saved where
  d : ℝ
  k : ℕ
  t₀ : ℝ
  t₁ : ℝ

def limit (q Z : ℝ) (g : ℝ → ℝ) (R : ℕ → ℝ) (m j : ℕ) :=
  if j = m then Z else threshold q Z (R (j+1)-R j) g

def save (q D Z : ℝ) (m : ℕ) (g : ℝ → ℝ) (C : Three) : Saved :=
  ⟨D,C.k,limit q Z g C.read m C.k,limit q Z g C.read m (C.k+1)⟩

def Saved.back (s : Saved) (q b : ℝ) : ℝ :=
  let x := s.d+b
  let t := if index q x = s.k then s.t₀ else s.t₁
  if residue q x ≤ t then residue q x else 0

theorem correct_limit (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (h1 : index q D ≤ j) (h2 : j ≤ index q D+1) (h3 : j ≤ m) :
    (y ≤ limit q Z g (sample q D m P).read m j ↔ lowerPiece Z g P m j y) := by
  unfold limit lowerPiece
  split
  · next h => simp [h]
  next h =>
    rw [read_exact _ _ _ (j+1) _ (by omega) (by omega) (by omega),
        read_exact _ _ _ j _ h1 (by omega) h3]
    rw [residual_test V (V.cut hq (sub_nonneg.mpr (hp (Nat.le_succ j)))) hz]
    simp [h]

theorem saved_back (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hd : 0 ≤ D) (hb : 0 ≤ b) (hs : b < q) (he : D+b ≤ Z+m*q) :
    (save q D Z m g (sample q D m P)).back q b = choose q Z m g P (D+b) := by
  obtain ⟨h1,h2⟩ := window hq hd hb hs
  have h3 := in_range hq hz (add_nonneg hd hb) he
  have l := correct_limit (y := residue q (D+b)) hq V hz hp h1 h2 h3
  have h : (if index q (D+b) = index q D then
        limit q Z g (sample q D m P).read m (index q D) else
        limit q Z g (sample q D m P).read m (index q D+1)) =
        limit q Z g (sample q D m P).read m (index q (D+b)) := by
    split
    · next eq => rw [eq]
    next neq => rw [show index q (D+b) = index q D+1 by omega]
  dsimp only [Saved.back,save,choose]
  change (if residue q (D+b) ≤
    (if index q (D+b) = index q D then limit q Z g (sample q D m P).read m (index q D)
      else limit q Z g (sample q D m P).read m (index q D+1)) then residue q (D+b) else 0) = _
  rw [h]
  split
  next yes =>
    exact (prior_cases _ _ _ _ _ _).elim (fun ok => ok.2.symm) (fun no => (no.1 (l.mp yes)).elim)
  next no =>
    exact (prior_cases _ _ _ _ _ _).elim (fun ok => (no (l.mpr ok.1)).elim) (fun bad => bad.2.symm)

theorem sampled_cost (hq : 0 < q) (V : Shape q Z g) (hz : Z < q)
    (hp : Monotone P) (hd : 0 ≤ D) (hb : 0 ≤ b) (hs : b < q) (he : D+b ≤ Z+m*q) :
    let S := sample q D m P
    let r := (save q D Z m g S).back q b
    S.read (loss q 0 (D+b-r)) + g r = cost q Z m g P (D+b) := by
  dsimp only
  rw [saved_back hq V hz hp hd hb hs he]
  let y := choose q Z m g P (D+b)
  have hx := add_nonneg hd hb
  obtain ⟨h1,h2⟩ := window hq hd hb hs
  obtain ⟨ha,hh,_,hc,_⟩ := physical hq V hz hp hx he
  have hj := lower_batch hq hz (unit_residue hq hx).1 (unit_residue hq hx).2.2 hh
    (show D+b-y ≤ (loss q 0 (D+b-y):ℝ)*q by simpa using reached hq 0 (D+b-y))
  have hu : loss q 0 (D+b-y) ≤ index q (D+b)+1 := by
    rw [loss_le hq]
    push_cast
    change 0 ≤ y at ha
    linarith [(grid hq hx).2]
  have hm : loss q 0 (D+b-y) ≤ m := (loss_le hq _ _ _).mpr (by simpa using hc)
  exact congrArg (· + g y) (read_exact q D m _ P (h1.trans hj) (hu.trans (by omega)) hm)

end Charge.WW.Quote
