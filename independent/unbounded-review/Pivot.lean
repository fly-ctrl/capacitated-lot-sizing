import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset
namespace Charge.Unbounded

/-! Floor-free lower certificate for the unbounded WW construction.

Left and right coordinates are indexed separately. Right index zero is
the terminal vertex E. The certificate applies to arbitrary feasible plans
after translating their balance inequalities and setup-cost identity into
the hypotheses below. No real floor, sorting step or periodicity is needed.
-/

variable {m : ℕ}

/-- An integer either stays below the pivot or pays at least one extra unit. -/
theorem integer_step {h w s : ℝ} {z k : ℤ} (hh : 1 ≤ h) (hw : h*w ≤ 1)
    (hs : 0 ≤ s) (feas : w + k - z ≤ s) :
    (k : ℝ) + h*w ≤ (z : ℝ) + h*s := by
  have hp : 0 ≤ h := by linarith
  by_cases hzk : z ≤ k
  · have hzk' : (z : ℝ) ≤ k := by exact_mod_cast hzk
    have bound := mul_le_mul_of_nonneg_left feas hp
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hzk')]
  · have hz : k + 1 ≤ z := by omega
    have hz' : (k : ℝ) + 1 ≤ z := by exact_mod_cast hz
    linarith [mul_nonneg hp hs]

/-- The two possibilities below also cover x in the gap (y-ε,y). -/
theorem left_pivot {ε x s y : ℝ} {z b : ℤ} (ep : 0 ≤ ε)
    (hx : x ≤ 1-ε) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (feas : x + b - y - z ≤ s) :
    (b : ℝ) - (1+ε)*y + ε * (if x+ε ≤ y then 1 else 0) ≤
      (z : ℝ) + (1+ε)*(s-x) := by
  have hh : 1 ≤ 1+ε := by linarith
  have hw : ∀ t : ℝ, t ≤ 1-ε → (1+ε)*t ≤ 1 := by
    intro t ht
    have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1+ε by linarith)
    nlinarith [sq_nonneg ε]
  by_cases d : x+ε ≤ y
  · rw [if_pos d]
    have h := integer_step (k:=b-1) (z:=z) hh (hw (x-y+1) (by linarith)) hs
      (by push_cast; linarith)
    push_cast at h
    linarith
  · rw [if_neg d]
    have h := integer_step (k:=b) (z:=z) hh (hw (x-y) (by linarith)) hs
      (by linarith)
    linarith

/-- Integer prefix shifts at the right vertices are at most b.
They are at most b-1 at vertices with strictly smaller offsets. -/
theorem right_pivot {r u y : ℝ} {z b : ℤ} (hr : 0 ≤ r)
    (hu : u < 1) (hy : 0 ≤ y) (h : (z : ℝ)-u ≤ (b : ℝ)-y) :
    r*(z : ℝ) ≤ r*(b : ℝ) - (if u < y then r else 0) := by
  by_cases lt : u < y
  · rw [if_pos lt]
    have a : z < b := by
      exact_mod_cast (show (z : ℝ) < b by linarith)
    have c : (z : ℝ) ≤ (b : ℝ)-1 := by
      exact_mod_cast (show z ≤ b-1 by omega)
    nlinarith [mul_le_mul_of_nonneg_left c hr]
  · rw [if_neg lt, sub_zero]
    have a : z < b+1 := by
      exact_mod_cast (show (z : ℝ) < (b : ℝ)+1 by linarith)
    have c : (z : ℝ) ≤ b := by exact_mod_cast (show z ≤ b by omega)
    exact mul_le_mul_of_nonneg_left c hr

def count (ε : ℝ) (x : Fin m → ℝ) (y : ℝ) : ℝ :=
  ∑ i, if x i + ε ≤ y then (1 : ℝ) else 0

def gap (ε : ℝ) (x s : Fin m → ℝ) (z : Fin m → ℤ)
    (r : Fin (m+1) → ℝ) (v : Fin (m+1) → ℤ) : ℝ :=
  (∑ i, ((z i : ℝ) + (1+ε)*(s i - x i))) - ∑ j, r j * (v j : ℝ)

structure Weights (ε : ℝ) (y r : Fin (m+1) → ℝ) : Prop where
  strict : StrictMono y
  lo : ∀ j, 0 ≤ y j
  hi : ∀ j, y j < 1
  nonneg : ∀ j, 0 ≤ r j
  total : ∑ j, r j = (m : ℝ)
  partialMass : ∀ j, (∑ k, if k < j then r k else 0) =
    (m : ℝ)*(1+ε)*y j - ε*(j.val : ℝ)


/-- A certificate for *every* plan. The witness is a maximizer of v j - y j. -/
theorem certificate {ε : ℝ} {x s : Fin m → ℝ} {z : Fin m → ℤ}
    {y r : Fin (m+1) → ℝ} {v : Fin (m+1) → ℤ} (ep : 0 ≤ ε)
    (w : Weights ε y r) (hx : ∀ i, x i ≤ 1-ε) (hs : ∀ i, 0 ≤ s i)
    (feas : ∀ i j, x i + v j - y j - z i ≤ s i) :
    ∃ j, ε * (count ε x (y j) - (j.val : ℝ)) ≤ gap ε x s z r v := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (univ : Finset (Fin (m+1)))
    (fun k => (v k : ℝ) - y k) univ_nonempty
  refine ⟨j, ?_⟩
  have hl := Finset.sum_le_sum (s := univ)
    (fun i _ => left_pivot ep (hx i) (w.lo j) (hs i) (feas i j))
  have hr := Finset.sum_le_sum (s := univ) (fun k _ =>
    right_pivot (w.nonneg k) (w.hi k) (w.lo j) (hj k (mem_univ _)))
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hl
  simp_rw [w.strict.lt_iff_lt] at hr
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, w.partialMass] at hr
  unfold count gap
  linarith

private theorem nat_filter {p q : ℕ} (h : p ≤ q) :
    ((range q).filter (fun i => i < p)) = range p := by
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem rank_count (j : Fin (m+1)) :
    (∑ i : Fin m, if i.succ ≤ j then (1 : ℝ) else 0) = (j.val : ℝ) := by
  calc
    _ = ∑ i : Fin m, if i.val < j.val then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      have e : i.succ ≤ j ↔ i.val < j.val := by
        change i.val + 1 ≤ j.val ↔ i.val < j.val
        omega
      simp only [e]
    _ = ∑ i ∈ range m, if i < j.val then (1 : ℝ) else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < j.val then (1 : ℝ) else 0) m
    _ = _ := by rw [Finset.sum_boole, nat_filter (by omega), card_range]

/-- For a permuted center, the rank count at each right index is exactly its index. -/
theorem count_center {ε : ℝ} {y : Fin (m+1) → ℝ} {x : Fin m → ℝ}
    (sy : StrictMono y) (π : Equiv.Perm (Fin m))
    (cx : ∀ i, x (π i) + ε = y i.succ) (j : Fin (m+1)) :
    count ε x (y j) = (j.val : ℝ) := by
  unfold count
  rw [← Equiv.sum_comp π (fun i => if x i + ε ≤ y j then (1 : ℝ) else 0)]
  simp_rw [cx, sy.le_iff_le]
  exact rank_count j

theorem center_lower {ε : ℝ} {x s : Fin m → ℝ} {z : Fin m → ℤ}
    {y r : Fin (m+1) → ℝ} {v : Fin (m+1) → ℤ} (ep : 0 ≤ ε)
    (w : Weights ε y r) (π : Equiv.Perm (Fin m))
    (cx : ∀ i, x (π i) + ε = y i.succ) (hs : ∀ i, 0 ≤ s i)
    (feas : ∀ i j, x i + v j - y j - z i ≤ s i) :
    0 ≤ gap ε x s z r v := by
  have hx (i : Fin m) : x i ≤ 1-ε := by
    obtain ⟨k, rfl⟩ := π.surjective i
    linarith [cx k, w.hi k.succ]
  obtain ⟨j,hj⟩ := certificate ep w hx hs feas
  simpa [count_center w.strict π cx j] using hj


/-! Explicit coefficients. The construction uses δ=4σ, ε=δ/(8m).
The algebra only needs 0<ε and 2ε≤δ. -/

def coordinate (δ ε : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else (k : ℝ)*δ + ε

def offset (δ ε : ℝ) (j : Fin (m+1)) : ℝ := coordinate δ ε j.val

def accumulated (m : ℕ) (δ ε : ℝ) (k : ℕ) : ℝ :=
  if k = m+1 then (m : ℝ)
  else (m : ℝ)*(1+ε)*coordinate δ ε k - ε*(k : ℝ)

def fee (δ ε : ℝ) (j : Fin (m+1)) : ℝ :=
  accumulated m δ ε (j.val+1) - accumulated m δ ε j.val

structure Spacing (m : ℕ) (δ ε : ℝ) : Prop where
  pm : 0 < m
  ep : 0 < ε
  small : 2*ε ≤ δ
  unit : ((m : ℝ)+1)*δ = 1

variable {δ ε : ℝ}

theorem Spacing.pos (a : Spacing m δ ε) : 0 < δ := by linarith [a.ep, a.small]

theorem Spacing.step (a : Spacing m δ ε) {i j : ℕ} (h : i < j) :
    coordinate δ ε i + δ ≤ coordinate δ ε j := by
  have hij : (i : ℝ)+1 ≤ (j : ℝ) := by
    exact_mod_cast (show i+1 ≤ j by omega)
  have step := mul_le_mul_of_nonneg_right hij a.pos.le
  simp only [coordinate, if_neg (show j ≠ 0 by omega)]
  by_cases zero : i = 0
  · subst i
    simp
    simp only [Nat.cast_zero] at step
    linarith [a.ep]
  · rw [if_neg zero]
    linarith

theorem Spacing.mono (a : Spacing m δ ε) :
    StrictMono (offset (m:=m) δ ε) := by
  intro i j lt
  have h := a.step (show i.val < j.val from lt)
  unfold offset
  linarith [a.pos]

theorem Spacing.lo (a : Spacing m δ ε) (j : Fin (m+1)) : 0 ≤ offset δ ε j := by
  have h := a.mono.monotone (show (0 : Fin (m+1)) ≤ j by exact Fin.zero_le j)
  simpa [offset, coordinate] using h

theorem Spacing.upper (a : Spacing m δ ε) (j : Fin (m+1)) :
    offset δ ε j ≤ 1-ε := by
  have hm : (j.val : ℝ) ≤ m := by exact_mod_cast (show j.val ≤ m by omega)
  have h := mul_le_mul_of_nonneg_right hm a.pos.le
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) a.pos.le
  unfold offset coordinate
  split <;> linarith [a.unit, a.small]

theorem accumulated_eq (δ ε : ℝ) (j : Fin (m+1)) :
    accumulated m δ ε j.val = (m : ℝ)*(1+ε)*offset δ ε j - ε*(j.val : ℝ) := by
  rw [accumulated, if_neg (show j.val ≠ m+1 by omega)]
  rfl

theorem accumulated_zero (m : ℕ) (δ ε : ℝ) : accumulated m δ ε 0 = 0 := by
  simp [accumulated,coordinate]

theorem Spacing.fee_pos (a : Spacing m δ ε) (j : Fin (m+1)) :
    0 < fee δ ε j := by
  have one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from a.pm)
  have mpos : 0 < (m : ℝ) := by linarith
  have hpos : 0 < 1+ε := by linarith [a.ep]
  have ge : 1 ≤ (m : ℝ)*(1+ε) := by nlinarith [mul_pos mpos a.ep]
  unfold fee
  rw [accumulated_eq δ ε j]
  by_cases last : j.val = m
  · rw [last, accumulated, if_pos rfl]
    have t := mul_pos (mul_pos mpos hpos) (sub_pos.mpr
      (show offset δ ε j < 1 by linarith [a.upper j, a.ep]))
    linarith
  · rw [accumulated, if_neg (show j.val+1 ≠ m+1 by omega)]
    push_cast
    have step := a.step (show j.val < j.val+1 by omega)
    have h1 := mul_le_mul_of_nonneg_left step (mul_pos mpos hpos).le
    have h2 := mul_le_mul_of_nonneg_right ge a.pos.le
    unfold offset
    linarith [a.small, a.ep]


theorem Spacing.weights (a : Spacing m δ ε) :
    Weights ε (offset (m:=m) δ ε) (fee δ ε) where
  strict := a.mono
  lo := a.lo
  hi := fun j => by linarith [a.upper j, a.ep]
  nonneg := fun j => (a.fee_pos j).le
  total := by
    let P := accumulated m δ ε
    calc
      _ = ∑ i ∈ range (m+1), (P (i+1) - P i) :=
        Fin.sum_univ_eq_sum_range (fun i => P (i+1) - P i) (m+1)
      _ = P (m+1) - P 0 := Finset.sum_range_sub P (m+1)
      _ = _ := by
        unfold P
        rw [accumulated_zero, accumulated, if_pos rfl, sub_zero]
  partialMass := by
    intro j
    let P := accumulated m δ ε
    calc
      _ = ∑ i ∈ range (m+1), if i < j.val then P (i+1) - P i else 0 :=
        Fin.sum_univ_eq_sum_range
          (fun i => if i < j.val then P (i+1) - P i else 0) (m+1)
      _ = ∑ i ∈ range j.val, (P (i+1) - P i) := by
        rw [← Finset.sum_filter, nat_filter (by omega)]
      _ = P j.val - P 0 := Finset.sum_range_sub P j.val
      _ = _ := by unfold P; rw [accumulated_zero, sub_zero, accumulated_eq δ ε j]

/-- Explicit center lower bound. Right index zero is the terminal vertex. -/
theorem Spacing.center (a : Spacing m δ ε)
    {x s : Fin m → ℝ} {z : Fin m → ℤ} {v : Fin (m+1) → ℤ}
    (π : Equiv.Perm (Fin m)) (cx : ∀ i, x (π i) = ((i.val : ℝ)+1)*δ)
    (hs : ∀ i, 0 ≤ s i)
    (feas : ∀ i j, x i + v j - offset δ ε j - z i ≤ s i) :
    0 ≤ gap ε x s z (fee δ ε) v := by
  apply center_lower a.ep.le a.weights π _ hs feas
  intro i
  simp [cx i, offset, coordinate]


/-- Overshooting each target by at most ε costs at most one in every rank. -/
theorem Spacing.count_box (a : Spacing m δ ε) {x : Fin m → ℝ}
    (π : Equiv.Perm (Fin m)) (hx : ∀ i, x (π i) ≤ offset δ ε i.succ)
    (j : Fin (m+1)) :
    (j.val : ℝ) - 1 ≤ count ε x (offset δ ε j) := by
  let k : Fin (m+1) := ⟨j.val-1, by omega⟩
  have hk : j.val ≤ k.val + 1 := by unfold k; simp; omega
  have hk' : (j.val : ℝ) ≤ (k.val : ℝ) + 1 := by exact_mod_cast hk
  apply le_trans (b:=(k.val : ℝ)) (by linarith)
  unfold count
  rw [← Equiv.sum_comp π (fun i => if x i + ε ≤ offset δ ε j then (1 : ℝ) else 0),
    ← rank_count k]
  apply sum_le_sum
  intro i _
  by_cases ok : i.succ ≤ k
  · have lt : i.succ.val < j.val := by
      have h1 : i.val + 1 ≤ j.val-1 := ok
      change i.val + 1 < j.val
      omega
    have step : offset δ ε i.succ + δ ≤ offset δ ε j := a.step lt
    have good : x (π i) + ε ≤ offset δ ε j := by
      linarith [a.small, a.ep, hx i]
    simp [ok,good]
  · rw [if_neg ok]
    split <;> norm_num

/-- Uniform lower bound throughout every closed box. No lower coordinate
bound is needed here. -/
theorem Spacing.box (a : Spacing m δ ε)
    {x s : Fin m → ℝ} {z : Fin m → ℤ} {v : Fin (m+1) → ℤ}
    (π : Equiv.Perm (Fin m)) (hx : ∀ i, x (π i) ≤ offset δ ε i.succ)
    (hs : ∀ i, 0 ≤ s i)
    (feas : ∀ i j, x i + v j - offset δ ε j - z i ≤ s i) :
    -ε ≤ gap ε x s z (fee δ ε) v := by
  have hx' (i : Fin m) : x i ≤ 1-ε := by
    obtain ⟨k, rfl⟩ := π.surjective i
    exact (hx k).trans (a.upper k.succ)
  obtain ⟨j,hj⟩ := certificate a.ep.le a.weights hx' hs feas
  have h := mul_le_mul_of_nonneg_left (a.count_box π hx j) a.ep.le
  linarith


/-! Bridge from the inventory equations. Edge i leads from vertex i to i+1,
so its demand, production and setup are those of period i+2 in ordinary
one-based period notation. Only vertices 0 through n-1 have meaning.
The first period setup is common to all plans. -/

variable {n : ℕ}

def coefficient (L : Fin m → ℕ) (R : Fin (m+1) → ℕ) (r : Fin (m+1) → ℝ)
    (t : ℕ) : ℝ :=
  (∑ i, if L i = t then (1 : ℝ) else 0) -
  ∑ j, if R j = t then r j else 0

def potential (L : Fin m → ℕ) (R : Fin (m+1) → ℕ) (r : Fin (m+1) → ℝ)
    (u : ℕ) : ℝ := ∑ t ∈ range u, coefficient L R r t

theorem pairing {L : Fin m → ℕ} {R : Fin (m+1) → ℕ} (r : Fin (m+1) → ℝ)
    (hL : ∀ i, L i < n) (hR : ∀ j, R j < n) (z : ℕ → ℝ) :
    (∑ t ∈ range n, coefficient L R r t * z t) =
      (∑ i, z (L i)) - ∑ j, r j * z (R j) := by
  have h {p : ℕ} (hp : p < n) (a : ℝ) :
      (∑ t ∈ range n, (if p = t then a else 0) * z t) = a * z p := by
    simp [ite_mul,hp]
  simp only [coefficient, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simpa only [one_mul] using h (hL i) 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact h (hR j) (r j)

theorem potential_last {L : Fin m → ℕ} {R : Fin (m+1) → ℕ}
    {r : Fin (m+1) → ℝ} (hL : ∀ i, L i < n) (hR : ∀ j, R j < n)
    (total : ∑ j, r j = (m : ℝ)) :
    potential L R r n = 0 := by
  simpa [potential,total] using pairing r hL hR (fun _ => 1)

/-- A feasible production sequence need not be full in positive periods.
Integer edge flags are used only via the upper production bound and the
prefix relation. -/
structure Path (n : ℕ) (L : Fin m → ℕ) (R : Fin (m+1) → ℕ)
    (x : Fin m → ℝ) (y : Fin (m+1) → ℝ) where
  stock : ℕ → ℝ
  u : ℕ → ℝ
  z : ℕ → ℤ
  b : ℕ → ℤ
  e : ℕ → ℤ
  prod : ℕ → ℝ
  demand : ℕ → ℝ
  hL : ∀ i, L i < n
  hR : ∀ j, R j < n
  lr : ∀ i j, L i ≤ R j
  lval : ∀ i, u (L i) = x i
  rval : ∀ j, u (R j) = y j
  stock_nn : ∀ t, t < n → 0 ≤ stock t
  dz : ∀ t, t+1 < n → z (t+1) = z t + e t - b t
  cap : ∀ t, t+1 < n → prod t ≤ 1 - (e t : ℝ)
  balance : ∀ t, t+1 < n → stock (t+1) = stock t + prod t - demand t
  req : ∀ t, t+1 < n → demand t = 1 - (b t : ℝ) + u t - u (t+1)


namespace Path

variable {L : Fin m → ℕ} {R : Fin (m+1) → ℕ} {x : Fin m → ℝ} {y : Fin (m+1) → ℝ}

theorem monotone_budget (a : Path n L R x y) {t v : ℕ} (h : t ≤ v) (hv : v < n) :
    a.stock v + a.z v - a.u v ≤ a.stock t + a.z t - a.u t := by
  induction h with
  | refl => exact le_rfl
  | @step v _ ih =>
    have hz : (a.z (v+1) : ℝ) = (a.z v : ℝ) + a.e v - a.b v := by
      exact_mod_cast a.dz v hv
    have prev := ih (by omega)
    linarith [a.cap v hv, a.balance v hv, a.req v hv]

theorem feasible (a : Path n L R x y) (i : Fin m) (j : Fin (m+1)) :
    x i + a.z (R j) - y j - a.z (L i) ≤ a.stock (L i) := by
  have h := a.monotone_budget (a.lr i j) (a.hR j)
  rw [a.lval, a.rval] at h
  linarith [a.stock_nn (R j) (a.hR j)]

/-- The final summand vanishes, so there is no extra setup after period n. -/
def setups (a : Path n L R x y) (r : Fin (m+1) → ℝ) : ℝ :=
  ∑ t ∈ range n, potential L R r (t+1) * ((a.b t : ℝ) - a.e t)

theorem summation_by_parts (a : Path n L R x y) {r : Fin (m+1) → ℝ}
    (total : ∑ j, r j = (m : ℝ)) :
    a.setups r = (∑ i, (a.z (L i) : ℝ)) - ∑ j, r j * (a.z (R j) : ℝ) := by
  let F := potential L R r
  let T := fun t => F t * (a.z t : ℝ)
  have fn : F n = 0 := potential_last a.hL a.hR total
  have tn : T n = 0 := by simp [T,fn]
  have t0 : T 0 = 0 := by simp [T,F,potential]
  have ht (t : ℕ) (mem : t ∈ range n) :
      coefficient L R r t * (a.z t : ℝ) -
        F (t+1) * ((a.b t : ℝ) - a.e t) = T (t+1) - T t := by
    have hF : F (t+1) = F t + coefficient L R r t := by
      simp only [F,potential,sum_range_succ]
    unfold T
    by_cases lt : t+1 < n
    · have hz : (a.z (t+1) : ℝ) = (a.z t : ℝ) + a.e t - a.b t := by
        exact_mod_cast a.dz t lt
      rw [hz,hF]
      ring
    · have h : t+1 = n := by have := mem_range.mp mem; omega
      have zero : F (t+1) = 0 := h.symm ▸ fn
      rw [zero]
      rw [zero] at hF
      linarith [congrArg (fun k => k * (a.z t : ℝ)) hF]
  have sum := Finset.sum_congr rfl ht
  rw [Finset.sum_sub_distrib, pairing r a.hL a.hR (fun i => (a.z i : ℝ)),
    Finset.sum_range_sub,tn,t0,sub_zero] at sum
  exact (sub_eq_zero.mp sum).symm

def difference (a : Path n L R x y) (ε : ℝ) (r : Fin (m+1) → ℝ) : ℝ :=
  a.setups r + ∑ i, (1+ε)*(a.stock (L i)-x i)

theorem gap_eq (a : Path n L R x y) (ε : ℝ) {r : Fin (m+1) → ℝ}
    (total : ∑ j, r j = (m : ℝ)) :
    a.difference ε r =
      gap ε x (fun i => a.stock (L i)) (fun i => a.z (L i))
            r (fun j => a.z (R j)) := by
  unfold difference gap
  rw [a.summation_by_parts total, Finset.sum_add_distrib]
  ring

end Path


/-- The suffix weights coincide with W_j from the reduction. -/
theorem Spacing.tail (a : Spacing m δ ε) (j : Fin (m+1)) :
    (∑ k, if j ≤ k then fee δ ε k else 0) =
      (m : ℝ)*(1+ε)*(1-offset δ ε j) - ε*((m : ℝ)-j.val) := by
  have split : (∑ k, if k < j then fee δ ε k else 0) +
      (∑ k, if j ≤ k then fee δ ε k else 0) = (m : ℝ) := by
    rw [← Finset.sum_add_distrib, ← a.weights.total]
    apply sum_congr rfl
    intro k _
    rcases lt_or_ge k j with h | h
    · simp [h,not_le.mpr h]
    · simp [h,not_lt.mpr h]
  rw [a.weights.partialMass] at split
  linarith

def leftIndex (i : Fin m) : ℕ := 2*i.val
def rightIndex (j : Fin (m+1)) : ℕ :=
  if j.val = 0 then 4*m-1 else 2*m + 2*(j.val-1)

theorem right_after (hm : 0 < m) (j : Fin (m+1)) :
    2*m ≤ rightIndex j := by unfold rightIndex; split <;> omega

theorem right_before (hm : 0 < m) (j : Fin (m+1)) :
    rightIndex j < 4*m := by unfold rightIndex; split <;> omega

theorem potential_eq (L : Fin m → ℕ) (R : Fin (m+1) → ℕ)
    (r : Fin (m+1) → ℝ) (t : ℕ) :
    potential L R r t = (∑ i, if L i < t then (1 : ℝ) else 0) -
      ∑ j, if R j < t then r j else 0 := by
  unfold potential coefficient
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    simp
  · rw [sum_comm]
    simp

/-- Every nonempty proper prefix has a strictly positive assigned setup. -/
theorem Spacing.positive_setup (a : Spacing m δ ε) (t : ℕ)
    (ht : 0 < t) (ht' : t < 4*m) :
    0 < potential leftIndex rightIndex (fee (m:=m) δ ε) t := by
  rw [potential_eq]
  by_cases low : t ≤ 2*m
  · have hR : ∀ j : Fin (m+1), ¬rightIndex j < t :=
      fun j => not_lt.mpr (low.trans (right_after a.pm j))
    simp only [hR,if_false,Finset.sum_const_zero, sub_zero]
    apply Finset.sum_pos'
    · intro i _
      split <;> norm_num
    · let zero : Fin m := ⟨0,a.pm⟩
      refine ⟨zero,mem_univ _,?_⟩
      simp [leftIndex,zero,ht]
  · have hL : ∀ i : Fin m, leftIndex i < t := by intro i; unfold leftIndex; omega
    simp only [hL, if_true, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, sub_pos]
    apply lt_of_lt_of_eq _ a.weights.total
    apply Finset.sum_lt_sum
    · intro j _
      split
      · exact le_rfl
      · exact (a.fee_pos j).le
    · refine ⟨0,mem_univ _,?_⟩
      have h0 : ¬rightIndex (m:=m) 0 < t := by
        simp [rightIndex]
        omega
      rw [if_neg h0]
      exact a.fee_pos 0


def sigma (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) + 1))
def epsilon (m : ℕ) : ℝ := sigma m / (2 * (m : ℝ))

theorem actual_spacing (hm : 0 < m) : Spacing m (4*sigma m) (epsilon m) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have pos : 0 < 4*((m : ℝ)+1) := by linarith
  have hσ : 0 < sigma m := div_pos (by norm_num) pos
  have unit : sigma m * (4 * ((m : ℝ)+1)) = 1 := div_mul_cancel₀ _ pos.ne'
  have hp : 0 < 2*(m : ℝ) := by linarith
  have ep : 0 < epsilon m := div_pos hσ hp
  have eq : epsilon m * (2*(m : ℝ)) = sigma m := div_mul_cancel₀ _ hp.ne'
  refine ⟨hm,ep,?_,?_⟩
  · nlinarith [mul_nonneg ep.le (sub_nonneg.mpr hm1)]
  · linarith

/-- Main unperturbed center lower certificate, using the actual parameters
and the displayed edge equations. -/
theorem center_cost (hm : 0 < m) {x : Fin m → ℝ}
    (π : Equiv.Perm (Fin m)) (cx : ∀ i, x (π i) = 4*((i.val : ℝ)+1)*sigma m)
    (a : Path (4*m) leftIndex rightIndex x (offset (4*sigma m) (epsilon m))) :
    0 ≤ a.difference (epsilon m) (fee (4*sigma m) (epsilon m)) := by
  have w := actual_spacing hm
  rw [a.gap_eq _ w.weights.total]
  apply w.center π _ (fun i => a.stock_nn (leftIndex i) (a.hL i)) a.feasible
  intro i
  rw [cx]
  ring

/-- Uniform unperturbed certificate on a region containing the closed box. -/
theorem box_cost (hm : 0 < m) {x : Fin m → ℝ}
    (π : Equiv.Perm (Fin m))
    (hx : ∀ i, x (π i) ≤ 4*((i.val : ℝ)+1)*sigma m + epsilon m)
    (a : Path (4*m) leftIndex rightIndex x (offset (4*sigma m) (epsilon m))) :
    -(epsilon m) ≤ a.difference (epsilon m) (fee (4*sigma m) (epsilon m)) := by
  have w := actual_spacing hm
  rw [a.gap_eq _ w.weights.total]
  apply w.box π _ (fun i => a.stock_nn (leftIndex i) (a.hL i)) a.feasible
  intro i
  simp only [offset, coordinate, Fin.val_succ,
    if_neg (Nat.succ_ne_zero _), Nat.cast_add, Nat.cast_one]
  linarith [hx i]

/-! Sharper lower bound inside the box. The pivot's own left coordinate
forces all earlier left inventories to see its displacement. -/

private theorem rank_left {x y s : ℝ} {z b : ℤ} (i k : Fin m)
    (ep : 0 ≤ ε) (hx : x ≤ 1-ε) (hy : 0 ≤ y) (hs : 0 ≤ s)
    (below : i < k → x+ε ≤ y) (feas : x + b - y - z ≤ s) :
    (b : ℝ) - (1+ε)*y + ε * (if i < k then 1 else 0) ≤
      (z : ℝ) + (1+ε)*(s-x) := by
  have h := left_pivot ep hx hy hs feas
  by_cases lt : i < k
  · rw [if_pos lt]
    rw [if_pos (below lt)] at h
    exact h
  · rw [if_neg lt]
    split at h <;> linarith

private theorem below_shift {x y s : ℝ} {z b : ℤ}
    (ep : 0 ≤ ε) (feas : x + b - y - z ≤ s) (shift : z < b) :
    (b : ℝ) - (1+ε)*y + ε ≤ (z : ℝ) + (1+ε)*(s-x) := by
  have hz : (z : ℝ)+1 ≤ (b : ℝ) := by exact_mod_cast (show z+1 ≤ b by omega)
  have h1 := mul_le_mul_of_nonneg_left feas (show 0 ≤ 1+ε by linarith)
  have h2 := mul_le_mul_of_nonneg_left hz ep
  linarith

private def bonus (π : Equiv.Perm (Fin m)) (k : Fin m) (ε extra : ℝ) (z b : ℤ)
    (i : Fin m) : ℝ :=
  if z < b then (if i = k then ε else 0)
  else extra * (if π i ≤ π k then 1 else 0)

private theorem bonus_sum (π : Equiv.Perm (Fin m)) (k : Fin m)
    (extra β : ℝ) (z b : ℤ) (neg : β ≤ 0)
    (upper : β ≤ ((π k).val + (1 : ℝ))*extra - ε) :
    ε + β ≤ ∑ i, bonus π k ε extra z b i := by
  by_cases lt : z < b
  · simp [bonus,lt,neg]
  · have hc : (∑ i, if π i ≤ π k then (1 : ℝ) else 0) =
        ((π k).val : ℝ) + 1 := by
      rw [Equiv.sum_comp π (fun i => if i ≤ π k then (1 : ℝ) else 0)]
      have h := rank_count (π k).succ
      simpa using h
    simp only [bonus, if_neg lt]
    rw [← Finset.mul_sum, hc]
    linarith

private theorem bonus_left (π : Equiv.Perm (Fin m)) (i k : Fin m)
    {x s : Fin m → ℝ} {z : Fin m → ℤ} {y : ℝ} {b : ℤ}
    (ep : 0 ≤ ε) (hx : ∀ a, x a ≤ 1-ε) (hs : ∀ a, 0 ≤ s a)
    (sep : ∀ a c, a < c → x (π a) + ε ≤ x (π c))
    (hxk : 0 ≤ x (π k)) (upper : x (π k) ≤ y)
    (feas : ∀ a, x a + b - y - z a ≤ s a)
    (early : ∀ a, a ≤ π k → x a + z (π k) - x (π k) - z a ≤ s a) :
    (b : ℝ) - (1+ε)*y + ε * (if i < k then 1 else 0) +
      bonus π k ε ((1+ε)*(y-x (π k))) (z (π k)) b i ≤
      (z (π i) : ℝ) + (1+ε)*(s (π i)-x (π i)) := by
  have normal := rank_left i k ep (hx (π i)) (hxk.trans upper) (hs (π i))
    (fun h => (sep i k h).trans upper) (feas (π i))
  unfold bonus
  by_cases lt : z (π k) < b
  · rw [if_pos lt]
    by_cases eq : i = k
    · subst i
      simpa using below_shift ep (feas (π k)) lt
    · simpa [eq] using normal
  · rw [if_neg lt]
    by_cases le : π i ≤ π k
    · rw [if_pos le]
      have hz : (b : ℝ) ≤ (z (π k) : ℝ) := by exact_mod_cast (not_lt.mp lt)
      have strengthened : x (π i) + b - x (π k) - z (π i) ≤ s (π i) := by
        linarith [early (π i) le]
      have h := rank_left i k ep (hx (π i)) hxk (hs (π i)) (sep i k) strengthened
      linarith
    · simpa [le] using normal


/-- Every common lower bound of zero and the m displayed linear scores is
a lower bound for the cost difference on the separated region. -/
theorem precise_certificate {x s : Fin m → ℝ} {z : Fin m → ℤ}
    {y r : Fin (m+1) → ℝ} {v : Fin (m+1) → ℤ} (ep : 0 ≤ ε)
    (w : Weights ε y r) (y0 : y 0 = 0) (π : Equiv.Perm (Fin m))
    (hx0 : ∀ i, 0 ≤ x i) (hx : ∀ i, x i ≤ 1-ε) (hs : ∀ i, 0 ≤ s i)
    (upper : ∀ i, x (π i) ≤ y i.succ)
    (sep : ∀ i k, i < k → x (π i) + ε ≤ x (π k))
    (feas : ∀ i j, x i + v j - y j - z i ≤ s i)
    (early : ∀ i k, i ≤ k → x i + z k - x k - z i ≤ s i)
    {β : ℝ} (neg : β ≤ 0)
    (scores : ∀ i, β ≤ ((π i).val + (1 : ℝ))*((1+ε)*(y i.succ-x (π i))) - ε) :
    β ≤ gap ε x s z r v := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (univ : Finset (Fin (m+1)))
    (fun k => (v k : ℝ) - y k) univ_nonempty
  have hr := Finset.sum_le_sum (s := univ) (fun k _ =>
    right_pivot (w.nonneg k) (w.hi k) (w.lo j) (hj k (mem_univ _)))
  simp_rw [w.strict.lt_iff_lt] at hr
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w.total, w.partialMass] at hr
  unfold gap
  cases j using Fin.cases with
  | zero =>
    have local0 (i : Fin m) : (v 0 : ℝ) ≤ (z i : ℝ) + (1+ε)*(s i-x i) := by
      have h := left_pivot ep (hx i) (w.lo 0) (hs i) (feas i 0)
      rw [y0] at h
      split at h <;> linarith
    have hl := Finset.sum_le_sum (s:=univ) (fun i _ => local0 i)
    rw [Finset.sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
    simp only [y0, Fin.val_zero, Nat.cast_zero] at hr
    linarith
  | succ k =>
    let extra := (1+ε)*(y k.succ-x (π k))
    have hb := bonus_sum π k extra β (z (π k)) (v k.succ) neg (scores k)
    have hl := Finset.sum_le_sum (s:=univ) (fun i _ =>
      bonus_left π i k ep hx hs sep (hx0 (π k)) (upper k)
        (fun a => feas a k.succ) (fun a => early a (π k)))
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hl
    have hc : (∑ i, if i < k then (1 : ℝ) else 0) = (k.val : ℝ) := by
      have h := rank_count k.castSucc
      simp only [Fin.val_castSucc] at h
      convert h using 1
      apply sum_congr rfl
      intro i _
      have hiff : i < k ↔ i.succ ≤ k.castSucc := by
        change i.val < k.val ↔ i.val + 1 ≤ k.val
        omega
      simp only [hiff]
    rw [hc, Equiv.sum_comp π (fun i => (z i : ℝ) + (1+ε)*(s i-x i))] at hl
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hr
    unfold extra at hb
    linarith


theorem epsilon_small (hm : 0 < m) : 2*epsilon m ≤ sigma m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hp : 0 < 2*(m : ℝ) := by linarith
  have eq : epsilon m * (2*(m : ℝ)) = sigma m := div_mul_cancel₀ _ hp.ne'
  have h := mul_le_mul_of_nonneg_left hm1 (actual_spacing hm).ep.le
  linarith

/-- Exact-form lower bound on the entire closed box for the stated parameters.
A separate constructive argument in README.md shows that the minimum over
zero and the linear scores is attainable. -/
theorem tight_box_cost (hm : 0 < m) {x : Fin m → ℝ}
    (π : Equiv.Perm (Fin m))
    (lo : ∀ i, 4*((i.val : ℝ)+1)*sigma m - sigma m ≤ x (π i))
    (hi : ∀ i, x (π i) ≤ 4*((i.val : ℝ)+1)*sigma m + epsilon m)
    (a : Path (4*m) leftIndex rightIndex x (offset (4*sigma m) (epsilon m)))
    {β : ℝ} (neg : β ≤ 0)
    (scores : ∀ i, β ≤ ((π i).val + (1 : ℝ)) *
      ((1+epsilon m)*(4*((i.val : ℝ)+1)*sigma m + epsilon m - x (π i))) - epsilon m) :
    β ≤ a.difference (epsilon m) (fee (4*sigma m) (epsilon m)) := by
  have w := actual_spacing hm
  have sp : 0 < sigma m := by linarith [w.pos]
  have eq (i : Fin m) : offset (4*sigma m) (epsilon m) i.succ =
      4*((i.val : ℝ)+1)*sigma m + epsilon m := by
    simp only [offset, coordinate, Fin.val_succ, if_neg (Nat.succ_ne_zero _),
      Nat.cast_add, Nat.cast_one]
    ring
  have h0 (i : Fin m) : 0 ≤ x i := by
    obtain ⟨k,rfl⟩ := π.surjective i
    linarith [lo k, mul_nonneg (Nat.cast_nonneg (α:=ℝ) k.val) sp.le]
  have hu (i : Fin m) : x (π i) ≤ offset (4*sigma m) (epsilon m) i.succ := by
    rw [eq]
    exact hi i
  have h1 (i : Fin m) : x i ≤ 1-epsilon m := by
    obtain ⟨k,rfl⟩ := π.surjective i
    exact (hu k).trans (w.upper k.succ)
  have sep (i k : Fin m) (lt : i < k) : x (π i) + epsilon m ≤ x (π k) := by
    have step : (i.val : ℝ)+1 ≤ (k.val : ℝ) := by
      exact_mod_cast (show i.val+1 ≤ k.val from lt)
    linarith [mul_le_mul_of_nonneg_right step sp.le, hi i, lo k, epsilon_small hm]
  have early (i k : Fin m) (le : i ≤ k) :
      x i + a.z (leftIndex k) - x k - a.z (leftIndex i) ≤ a.stock (leftIndex i) := by
    have h := a.monotone_budget
      (show leftIndex i ≤ leftIndex k by unfold leftIndex; omega) (a.hL k)
    rw [a.lval,a.lval] at h
    linarith [a.stock_nn (leftIndex k) (a.hL k)]
  rw [a.gap_eq _ w.weights.total]
  apply precise_certificate w.ep.le w.weights (by simp [offset, coordinate]) π h0 h1
    (fun i => a.stock_nn (leftIndex i) (a.hL i)) hu sep a.feasible early neg
  intro i
  rw [eq]
  exact scores i

end Charge.Unbounded

#print axioms Charge.Unbounded.certificate
#print axioms Charge.Unbounded.Spacing.tail
#print axioms Charge.Unbounded.Spacing.positive_setup
#print axioms Charge.Unbounded.center_cost
#print axioms Charge.Unbounded.box_cost
#print axioms Charge.Unbounded.precise_certificate
#print axioms Charge.Unbounded.tight_box_cost

