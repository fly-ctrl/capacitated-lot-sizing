import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset
namespace Charge.Surcharge

/-!
A common surcharge in addition to the charge per unit batch.

The physical problem has real production and real inventory. Each positive
batch may be only partly filled. The objective uses the actual ceiling, a
single surcharge whenever this ceiling is positive, unit production cost
and unit holding cost. The decision problem quantifies over schedules,
without a promise of integrality or a fixed opening pattern.

The reduction below has n+1 input items and n+2 periods. Time i in Fin N
moves stock from time i.val to i.val+1, so stock at time zero is initial.
-/

variable {N : ℕ}

structure Plant (N : ℕ) where
  demand : Fin N → ℕ
  limit : Fin N → ℕ
  fee : Fin N → ℕ
  setup : ℕ

def paid (x : ℝ) : ℕ := ⌈x⌉₊

def Plant.quote (p : Plant N) (i : Fin N) (j : ℕ) : ℕ :=
  p.fee i * j + if j = 0 then 0 else p.setup

def holding (N : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ i : Fin N, s (i.val + 1)

def Plant.bill (p : Plant N) (u : Fin N → ℝ) (s : ℕ → ℝ) : ℝ :=
  (∑ i, u i) + ((∑ i, p.quote i (paid (u i)) : ℕ) : ℝ) + holding N s

structure Feasible (p : Plant N) (u : Fin N → ℝ) (s : ℕ → ℝ) : Prop where
  start : s 0 = 0
  finish : s N = 0
  nn : ∀ i, 0 ≤ u i
  fits : ∀ i, u i ≤ p.limit i
  stock : ∀ k, k ≤ N → 0 ≤ s k
  balance : ∀ i : Fin N, s i.val + u i = p.demand i + s (i.val + 1)

/-- The original, unlimited-warehouse continuous decision problem. -/
def Accepts (p : Plant N) (budget : ℕ) : Prop :=
  ∃ u s, Feasible p u s ∧ p.bill u s ≤ budget

def AcceptsBounded (p : Plant N) (budget bound : ℕ) : Prop :=
  ∃ u s, Feasible p u s ∧ p.bill u s ≤ budget ∧ ∀ k, k ≤ N → s k ≤ bound

def prefixQty (f : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then f i else 0

theorem prefix_zero (f : Fin N → ℝ) : prefixQty f 0 = 0 := by
  simp [prefixQty]

theorem prefix_all (f : Fin N → ℝ) : prefixQty f N = ∑ i, f i := by
  unfold prefixQty
  exact sum_congr rfl fun i _ => if_pos i.isLt

theorem prefix_next (f : Fin N → ℝ) (i : Fin N) :
    prefixQty f (i.val+1) = prefixQty f i.val + f i := by
  have h : ∀ j : Fin N, (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if j = i then f j else 0) := by
    intro j
    by_cases he : j = i
    · subst j
      simp
    rw [if_neg he, add_zero]
    have hne : j.val ≠ i.val := fun hz => he (Fin.ext hz)
    split_ifs <;> first | rfl | omega
  unfold prefixQty
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]

theorem prefix_nonneg {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    0 ≤ prefixQty f k := by
  exact sum_nonneg (fun i _ => by split <;> simp [hf i])

theorem prefix_le {f : Fin N → ℝ} (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    prefixQty f k ≤ ∑ i, f i := by
  exact sum_le_sum (fun i _ => by split <;> simp [hf i])

namespace Plant

theorem quote_mono (p : Plant N) (i : Fin N) : Monotone (p.quote i) := by
  intro j k hjk
  unfold quote
  refine Nat.add_le_add (Nat.mul_le_mul_left _ hjk) ?_
  by_cases hk : k = 0
  · have hj : j = 0 := by omega
    simp [hj, hk]
  rw [if_neg hk]
  split <;> omega

end Plant

variable {p : Plant N} {u : Fin N → ℝ} {s : ℕ → ℝ}

namespace Feasible

theorem ledger (v : Feasible p u s) (k : ℕ) (hk : k ≤ N) :
    prefixQty u k = prefixQty (fun i => (p.demand i : ℝ)) k + s k := by
  induction k with
  | zero => simp [prefix_zero, v.start]
  | succ k ih =>
    let i : Fin N := ⟨k, hk⟩
    rw [prefix_next u i, prefix_next _ i, ih (by omega), add_assoc, v.balance i, add_assoc]

theorem total (v : Feasible p u s) : ∑ i, u i = ((∑ i, p.demand i : ℕ) : ℝ) := by
  have h := v.ledger N le_rfl
  rw [prefix_all, prefix_all, v.finish, add_zero] at h
  rw [Nat.cast_sum]
  exact h

theorem bounded (v : Feasible p u s) (k : ℕ) (hk : k ≤ N) :
    s k ≤ ((∑ i, p.demand i : ℕ) : ℝ) := by
  rw [← v.total]
  refine le_trans ?_ (prefix_le v.nn k)
  rw [v.ledger k hk]
  exact le_add_of_nonneg_left (prefix_nonneg (fun i => Nat.cast_nonneg (p.demand i)) k)

theorem permissions (v : Feasible p u s) (i : Fin N) : paid (u i) ≤ p.limit i :=
  Nat.ceil_le.mpr (v.fits i)

theorem holding_nonneg (v : Feasible p u s) : 0 ≤ holding N s :=
  sum_nonneg (fun i _ => v.stock _ i.isLt)

theorem holding_bound (v : Feasible p u s) :
    holding N s ≤ ((N * ∑ i, p.demand i : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin N, ((∑ i, p.demand i : ℕ) : ℝ) :=
      sum_le_sum (fun i _ => v.bounded _ i.isLt)
    _ = _ := by simp

end Feasible

theorem unrestricted_eq_bounded (p : Plant N) (budget : ℕ) :
    Accepts p budget ↔ AcceptsBounded p budget (∑ i, p.demand i) := by
  constructor
  · rintro ⟨u,s,v,h⟩
    exact ⟨u,s,v,h,v.bounded⟩
  · rintro ⟨u,s,v,h,_⟩
    exact ⟨u,s,v,h⟩


/-! Any feasible real plan admits an integer plan at no greater cost.

We floor all stocks at once. This direct proof is independent of the
backward-minimum-inventory argument in the paper.
-/

theorem paid_nat (k : ℕ) : paid (k : ℝ) = k := Nat.ceil_natCast _

theorem paid_active {x : ℝ} : 0 < paid x ↔ 0 < x := Nat.ceil_pos

theorem Feasible.floor_balance (v : Feasible p u s) (i : Fin N) :
    ⌊s i.val⌋₊ ≤ ⌊s (i.val+1)⌋₊ + p.demand i ∧
    ⌊s (i.val+1)⌋₊ + p.demand i ≤ ⌊s i.val⌋₊ + paid (u i) := by
  have h := v.balance i
  have h1 : s i.val ≤ s (i.val+1) + p.demand i := by linarith [v.nn i]
  have h2 : s (i.val+1) + p.demand i ≤ s i.val + (paid (u i) : ℝ) := by
    linarith [show u i ≤ (paid (u i) : ℝ) from Nat.le_ceil _]
  have l := Nat.floor_mono h1
  have r := Nat.floor_mono h2
  rw [Nat.floor_add_natCast (v.stock _ i.isLt)] at l r
  rw [Nat.floor_add_natCast (v.stock _ i.isLt.le)] at r
  exact ⟨l,r⟩

theorem Feasible.integer_witness (v : Feasible p u s) :
    ∃ a : Fin N → ℕ, ∃ b : ℕ → ℕ,
      Feasible p (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) ∧
      (∀ i, a i ≤ paid (u i)) ∧
      (∀ k, k ≤ N → (b k : ℝ) ≤ s k) ∧
      p.bill (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) ≤ p.bill u s := by
  let b (k : ℕ) := ⌊s k⌋₊
  let a (i : Fin N) := b (i.val+1) + p.demand i - b i.val
  have cap (i : Fin N) : a i ≤ paid (u i) := by
    unfold a b
    have := (v.floor_balance i).2
    omega
  have stock (k : ℕ) (hk : k ≤ N) : (b k : ℝ) ≤ s k := Nat.floor_le (v.stock k hk)
  have w : Feasible p (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) := by
    refine ⟨?_,?_,fun i => Nat.cast_nonneg _,?_,fun k _ => Nat.cast_nonneg _,?_⟩
    · simp [b, v.start]
    · simp [b, v.finish]
    · intro i
      exact Nat.cast_le.mpr ((cap i).trans (v.permissions i))
    · intro i
      have he : b i.val + a i = p.demand i + b (i.val+1) := by
        unfold a b
        have := (v.floor_balance i).1
        omega
      exact_mod_cast he
  refine ⟨a,b,w,cap,stock,?_⟩
  have q : (∑ i, p.quote i (paid (a i : ℝ))) ≤ ∑ i, p.quote i (paid (u i)) := by
    refine sum_le_sum (fun i _ => p.quote_mono i ?_)
    rw [paid_nat]
    exact cap i
  unfold Plant.bill
  rw [w.total, v.total]
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr q))
    (sum_le_sum (fun i _ => stock _ i.isLt))

/-- A plan with natural outputs and natural end stocks suffices.
The storage bound here is the input's total demand. -/
theorem integer_acceptance (p : Plant N) (budget : ℕ) :
    Accepts p budget ↔
    ∃ a : Fin N → ℕ, ∃ b : ℕ → ℕ,
      Feasible p (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) ∧
      (∀ i, a i ≤ p.limit i) ∧
      (∀ k, k ≤ N → b k ≤ ∑ i, p.demand i) ∧
      p.bill (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) ≤ budget := by
  constructor
  · rintro ⟨u, s, v, h⟩
    obtain ⟨a,b,w,cap,_,cost⟩ := v.integer_witness
    exact ⟨a,b,w,fun i => (cap i).trans (v.permissions i),
      fun k hk => Nat.cast_le.mp (w.bounded k hk), cost.trans h⟩
  · rintro ⟨a,b,w,_,_,cost⟩
    exact ⟨_,_,w,cost⟩


/-! A positive, sorted SUBSET SUM input with n+1 positions.
Distinct positions may have equal values. -/

structure Source (n : ℕ) where
  a : Fin (n+1) → ℕ
  pos : ∀ i, 0 < a i
  sorted : Antitone a
  T : ℕ
  target_pos : 0 < T
  target_le : T ≤ ∑ i, a i
  lam : ℕ
  lam_ge : 2 ≤ lam

namespace Source

variable {n : ℕ} (d : Source n)

def Yes : Prop := ∃ S : Finset (Fin (n+1)), ∑ i ∈ S, d.a i = d.T

def A : ℕ := max (n+1) (d.a 0)
def Q : ℕ := d.A + d.T
def L : ℕ := (n+3) * d.Q
def F : ℕ := d.A * (d.L+1)
def C : ℕ := d.lam * d.F
def budget : ℕ := (d.C+1) * d.Q + d.L

def cap : Fin (n+2) → ℕ := Fin.cons (α := fun _ => ℕ) d.A d.a

def price (i : Fin (n+2)) : ℕ := d.C - d.F / d.cap i

def demand (i : Fin (n+2)) : ℕ :=
  if i.val < n+1 then 1 else d.Q - (n+1)

def plant : Plant (n+2) := ⟨d.demand,d.cap,d.price,d.F⟩

theorem A_ge : n+1 ≤ d.A := le_max_left _ _
theorem A_pos : 0 < d.A := (Nat.succ_pos n).trans_le d.A_ge
theorem Q_gt : n+1 < d.Q :=
  d.A_ge.trans_lt (Nat.lt_add_of_pos_right d.target_pos)

theorem F_gt : d.L < d.F :=
  Nat.le_mul_of_pos_left (d.L+1) d.A_pos

theorem F_pos : 0 < d.F := Nat.zero_lt_of_lt d.F_gt

theorem C_ge : d.F ≤ d.C :=
  Nat.le_mul_of_pos_left d.F (by have := d.lam_ge; omega : 0 < d.lam)

theorem C_gt : d.L < d.C := d.F_gt.trans_le d.C_ge

@[simp] theorem cap_zero : d.cap 0 = d.A := Fin.cons_zero _ _

@[simp] theorem cap_succ (i : Fin (n+1)) : d.cap i.succ = d.a i :=
  Fin.cons_succ _ _ _

theorem cap_pos (i : Fin (n+2)) : 0 < d.cap i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [cap_zero]
    exact d.A_pos
  · rw [cap_succ]
    exact d.pos j

theorem cap_le (i : Fin (n+2)) : d.cap i ≤ d.A := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact le_of_eq d.cap_zero
  · rw [cap_succ]
    exact (d.sorted (Fin.zero_le j)).trans (le_max_right _ _)

theorem cap_order : Antitone d.cap := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro k _
    rw [cap_zero]
    exact d.cap_le k
  · intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · intro h
      have : j.val + 1 ≤ 0 := h
      omega
    · intro h
      rw [cap_succ, cap_succ]
      exact d.sorted (Fin.succ_le_succ_iff.mp h)

theorem demand_pos (i : Fin (n+2)) : 0 < d.demand i := by
  unfold demand
  have := d.Q_gt
  split <;> omega

theorem demand_sum : ∑ i, d.demand i = d.Q := by
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin (n+1)) : d.demand i.castSucc = 1 :=
    if_pos i.isLt
  have hl : d.demand (Fin.last (n+1)) = d.Q - (n+1) :=
    if_neg (Nat.lt_irrefl _)
  simp_rw [h, hl]
  simp [Nat.add_sub_of_le d.Q_gt.le]

theorem price_order : Antitone d.price := by
  intro i j hij
  exact Nat.sub_le_sub_left
    (Nat.div_le_div_left (d.cap_order hij) (d.cap_pos j)) _

theorem price_lower (i : Fin (n+2)) : (d.lam-1)*d.F ≤ d.price i := by
  rw [Nat.sub_mul, one_mul]
  exact Nat.sub_le_sub_left (Nat.div_le_self _ _) _

theorem price_pos (i : Fin (n+2)) : 0 < d.price i := by
  have h : 0 < d.lam-1 := by have := d.lam_ge; omega
  exact (Nat.mul_pos h d.F_pos).trans_le (d.price_lower i)

/-- An arbitrarily small uniform surcharge fraction, as a real inequality. -/
theorem small_ratio (i : Fin (n+2)) :
    (d.F : ℝ) / d.price i ≤ 1 / ((d.lam : ℝ) - 1) := by
  have hp : (0 : ℝ) < d.price i := by exact_mod_cast d.price_pos i
  have hl : (2 : ℝ) ≤ d.lam := by exact_mod_cast d.lam_ge
  apply (div_le_div_iff₀ hp (by linarith : (0 : ℝ) < d.lam-1)).mpr
  rw [one_mul, mul_comm]
  have h := Nat.cast_le (α := ℝ) |>.mpr (d.price_lower i)
  rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ d.lam from le_trans (by decide) d.lam_ge),
    Nat.cast_one] at h
  exact h

theorem quotient_large (i : Fin (n+2)) :
    d.L + 1 ≤ d.F / d.cap i := by
  rw [Nat.le_div_iff_mul_le (d.cap_pos i), mul_comm]
  exact Nat.mul_le_mul_right _ (d.cap_le i)


/-! The extra cost beyond the common batch rate C. -/

def extra (i : Fin (n+2)) (j : ℕ) : ℕ :=
  if j = 0 then 0 else d.F - d.F / d.cap i * j

theorem quote_identity (i : Fin (n+2)) (j : ℕ) (hj : j ≤ d.cap i) :
    d.plant.quote i j = d.C * j + d.extra i j := by
  have h1 : d.F / d.cap i * j ≤ d.F :=
    (Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self _ _)
  have h2 := Nat.mul_le_mul_right j ((Nat.div_le_self d.F (d.cap i)).trans d.C_ge)
  change (d.C - d.F / d.cap i) * j + (if j = 0 then 0 else d.F) = _
  rw [Nat.sub_mul, extra]
  by_cases h : j = 0
  · simp [h]
  rw [if_neg h, if_neg h]
  omega

theorem extra_full (i : Fin (n+2)) :
    d.extra i (d.cap i) = d.F % d.cap i := by
  rw [extra, if_neg (d.cap_pos i).ne', Nat.mul_comm]
  have h := Nat.mod_add_div d.F (d.cap i)
  omega

theorem extra_small (i : Fin (n+2)) (j : ℕ) (hj : j = 0 ∨ j = d.cap i) :
    d.extra i j ≤ j := by
  rcases hj with rfl | rfl
  · simp [extra]
  rw [extra_full]
  exact (Nat.mod_lt _ (d.cap_pos i)).le

theorem extra_partial (i : Fin (n+2)) (j : ℕ) (h0 : 0 < j) (h1 : j < d.cap i) :
    d.L + 1 ≤ d.extra i j := by
  rw [extra, if_neg h0.ne']
  have h : d.F / d.cap i * (j + 1) ≤ d.F :=
    (Nat.mul_le_mul_left _ h1).trans (Nat.div_mul_le_self _ _)
  rw [Nat.mul_succ] at h
  have := d.quotient_large i
  omega

def count (u : Fin (n+2) → ℝ) : ℕ := ∑ i, paid (u i)

def penalty (u : Fin (n+2) → ℝ) : ℕ := ∑ i, d.extra i (paid (u i))

variable {w : Fin (n+2) → ℝ} {b : ℕ → ℝ}

theorem volume (v : Feasible d.plant w b) : ∑ i, w i = (d.Q : ℝ) := by
  rw [v.total]
  exact congrArg Nat.cast d.demand_sum

theorem volume_le_count (v : Feasible d.plant w b) : d.Q ≤ count w := by
  apply (Nat.cast_le (α := ℝ)).mp
  rw [← d.volume v, count, Nat.cast_sum]
  exact sum_le_sum (fun i _ => Nat.le_ceil _)

theorem bill_identity (v : Feasible d.plant w b) :
    d.plant.bill w b = ((d.Q + d.C * count w + d.penalty w : ℕ) : ℝ) +
      holding (n+2) b := by
  have e : (∑ i, d.plant.quote i (paid (w i))) =
      d.C * count w + d.penalty w := by
    unfold count penalty
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => d.quote_identity _ _ (v.permissions i))
  rw [Plant.bill, d.volume v, e, Nat.add_assoc d.Q]
  simp only [Nat.cast_add]

theorem exact_counts (v : Feasible d.plant w b)
    (cheap : d.plant.bill w b ≤ d.budget) :
    count w = d.Q ∧ d.penalty w ≤ d.L := by
  rw [d.bill_identity v] at cheap
  have h0 : d.Q + d.C * count w + d.penalty w ≤ d.budget := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact le_trans (le_add_of_nonneg_right v.holding_nonneg) cheap
  rw [budget, Nat.add_mul, one_mul] at h0
  have hj := d.volume_le_count v
  have hc := d.C_gt
  have he : count w = d.Q := by
    by_contra hne
    have ht : d.Q + 1 ≤ count w := by omega
    have hmul := Nat.mul_le_mul_left d.C ht
    rw [Nat.mul_succ] at hmul
    omega
  rw [he] at h0
  exact ⟨he,by omega⟩

theorem no_fractional_output (v : Feasible d.plant w b)
    (h : count w = d.Q) (i : Fin (n+2)) : w i = (paid (w i) : ℝ) := by
  have hsum : ∑ j, w j = ∑ j, (paid (w j) : ℝ) := by
    rw [← Nat.cast_sum, d.volume v, ← h]
    rfl
  exact (sum_eq_sum_iff_of_le (fun j _ => Nat.le_ceil (w j))).mp hsum i (mem_univ _)

/-- No intermediate batch count and no fractional production can meet
the constructed threshold, even though the schedules quantify over reals. -/
theorem rigidity (v : Feasible d.plant w b)
    (cheap : d.plant.bill w b ≤ d.budget) (i : Fin (n+2)) :
    w i = 0 ∨ w i = (d.cap i : ℝ) := by
  obtain ⟨hc,hr⟩ := d.exact_counts v cheap
  rw [d.no_fractional_output v hc i]
  by_cases hz : paid (w i) = 0
  · exact Or.inl (by rw [hz, Nat.cast_zero])
  have hm : paid (w i) ≤ d.cap i := v.permissions i
  rcases eq_or_lt_of_le hm with he | hl
  · exact Or.inr (congrArg Nat.cast he)
  have he := d.extra_partial i _ (Nat.pos_of_ne_zero hz) hl
  have hs : d.extra i (paid (w i)) ≤ d.penalty w :=
    single_le_sum (f := fun j => d.extra j (paid (w j)))
      (fun j _ => Nat.zero_le _) (mem_univ i)
  omega


theorem full_affordable (v : Feasible d.plant w b)
    (h : ∀ i, w i = 0 ∨ w i = (d.cap i : ℝ)) : d.plant.bill w b ≤ d.budget := by
  have hv : ∀ i, (paid (w i) : ℝ) = w i := by
    intro i
    rcases h i with hi|hi
    · simp [hi, paid]
    rw [hi, paid_nat]
  have hcount : count w = d.Q := by
    apply (Nat.cast_inj (R := ℝ)).mp
    rw [count, Nat.cast_sum, ← d.volume v]
    exact sum_congr rfl (fun i _ => hv i)
  have hpen : d.penalty w ≤ count w := by
    refine sum_le_sum (fun i _ => d.extra_small i _ ?_)
    rcases h i with hi|hi
    · simp [hi, paid]
    exact Or.inr (by rw [hi, paid_nat])
  have hs : holding (n+2) b ≤ (((n+2)*d.Q : ℕ) : ℝ) := by
    have hsum : ∑ i, d.plant.demand i = d.Q := d.demand_sum
    rw [← hsum]
    exact v.holding_bound
  rw [d.bill_identity v]
  refine le_trans (add_le_add le_rfl hs) ?_
  rw [← Nat.cast_add, Nat.cast_le]
  rw [hcount] at hpen ⊢
  unfold budget L
  rw [Nat.add_mul d.C 1 d.Q, one_mul, Nat.succ_mul (n+2) d.Q]
  omega

theorem bill_iff (v : Feasible d.plant w b) :
    d.plant.bill w b ≤ d.budget ↔ ∀ i, w i = 0 ∨ w i = (d.cap i : ℝ) :=
  ⟨d.rigidity v, d.full_affordable v⟩


/-! Explicit maps between target subsets and affordable production vectors.
All stock bounds follow from conservation, not from witness assumptions. -/

def choice (S : Finset (Fin (n+1))) : Fin (n+2) → ℕ :=
  Fin.cons (α := fun _ => ℕ) d.A (fun i => if i ∈ S then d.a i else 0)

def output (S : Finset (Fin (n+1))) (i : Fin (n+2)) : ℝ := d.choice S i

def trace (S : Finset (Fin (n+1))) (k : ℕ) : ℝ :=
  prefixQty (d.output S) k - prefixQty (fun i => (d.demand i : ℝ)) k

def chosen (w : Fin (n+2) → ℝ) : Finset (Fin (n+1)) :=
  univ.filter (fun i => 0 < paid (w i.succ))

variable (S : Finset (Fin (n+1)))

@[simp] theorem choice_zero : d.choice S 0 = d.A := Fin.cons_zero _ _

@[simp] theorem choice_succ (i : Fin (n+1)) :
    d.choice S i.succ = if i ∈ S then d.a i else 0 := Fin.cons_succ _ _ _

theorem read_back : chosen (d.output S) = S := by
  ext i
  simp only [chosen, mem_filter, mem_univ, true_and, output, paid_nat, choice_succ]
  by_cases hi : i ∈ S
  · simp [hi, d.pos i]
  simp [hi]

theorem full_choice (i : Fin (n+2)) :
    d.output S i = 0 ∨ d.output S i = (d.cap i : ℝ) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .inr (by simp [output])
  · by_cases hj : j ∈ S <;> simp [output, hj]

theorem choice_sum : ∑ i, d.choice S i = d.A + ∑ i ∈ S, d.a i := by
  rw [Fin.sum_univ_succ, choice_zero]
  simp_rw [choice_succ]
  rw [sum_ite_mem, univ_inter]

theorem demand_prefix (k : ℕ) (hk : k ≤ n+1) :
    prefixQty (fun i => (d.demand i : ℝ)) k = k := by
  induction k with
  | zero => simp [prefix_zero]
  | succ k ih =>
    let i : Fin (n+2) := ⟨k,by omega⟩
    have he : d.demand i = 1 := if_pos hk
    rw [prefix_next _ i, he, ih (by omega)]
    simp

theorem first_full (a : Fin (n+2) → ℕ) (initial : a 0 = d.A)
    (cap : ∀ i, a i ≤ d.cap i) (exactTotal : ∑ i, a i = d.Q) :
    Feasible d.plant (fun i => (a i : ℝ))
      (fun k => prefixQty (fun i => (a i : ℝ)) k -
        prefixQty (fun i => (d.demand i : ℝ)) k) := by
  have final : prefixQty (fun i => (a i : ℝ)) (n+2) -
      prefixQty (fun i => (d.demand i : ℝ)) (n+2) = 0 := by
    rw [prefix_all, prefix_all, ← Nat.cast_sum, ← Nat.cast_sum,
      d.demand_sum, exactTotal, sub_self]
  refine ⟨?_,final,fun i => Nat.cast_nonneg _,fun i => Nat.cast_le.mpr (cap i),?_,?_⟩
  · simp [prefix_zero]
  · intro k hk
    by_cases hlast : k = n+2
    · rw [hlast, final]
    by_cases hfirst : k = 0
    · simp [hfirst, prefix_zero]
    rw [d.demand_prefix k (by omega), sub_nonneg]
    have h : k ≤ d.A := (show k ≤ n+1 by omega).trans d.A_ge
    let t (i : Fin (n+2)) : ℝ := if i.val < k then a i else 0
    have hn : ∀ i ∈ univ, 0 ≤ t i := by
      intro i _
      unfold t
      split
      · exact Nat.cast_nonneg _
      exact le_rfl
    have e : t 0 = d.A := by simp [t, initial, Nat.pos_of_ne_zero hfirst]
    exact le_trans (Nat.cast_le.mpr h)
      (le_trans e.symm.le (single_le_sum hn (mem_univ 0)))
  · intro i
    rw [prefix_next _ i, prefix_next _ i]
    change _ = (d.demand i : ℝ) + _
    ring

theorem encode (target : ∑ i ∈ S, d.a i = d.T) :
    Feasible d.plant (d.output S) (d.trace S) := by
  apply d.first_full (d.choice S) (d.choice_zero S)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rw [choice_succ, cap_succ]
      split <;> omega
  · rw [d.choice_sum, target, Q]

/-- Even a NO instance is physically feasible. -/
theorem can_fill {m : ℕ} (a : Fin m → ℕ) (target : ℕ) (h : target ≤ ∑ i, a i) :
    ∃ x : Fin m → ℕ, (∀ i, x i ≤ a i) ∧ ∑ i, x i = target := by
  induction m generalizing target with
  | zero =>
    refine ⟨a,fun _ => le_rfl,?_⟩
    simp at h
    simp [h]
  | succ m ih =>
    rw [Fin.sum_univ_succ] at h
    obtain ⟨x,hx,total⟩ := ih (fun i => a i.succ) (target - a 0) (by omega)
    let y : Fin (m+1) → ℕ := Fin.cons (α := fun _ => ℕ) (min target (a 0)) x
    refine ⟨y,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact min_le_right _ _
      · simpa [y] using hx j
    · rw [Fin.sum_univ_succ]
      simp only [y, Fin.cons_zero, Fin.cons_succ, total]
      omega

theorem always_feasible :
    ∃ w b, Feasible d.plant w b := by
  obtain ⟨x,hx,total⟩ := can_fill d.a d.T d.target_le
  let y : Fin (n+2) → ℕ := Fin.cons (α := fun _ => ℕ) d.A x
  have cap (i : Fin (n+2)) : y i ≤ d.cap i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [y]
    · simpa [y] using hx j
  have eq : ∑ i, y i = d.Q := by
    rw [Fin.sum_univ_succ]
    simp [y, total, Q]
  exact ⟨_,_,d.first_full y rfl cap eq⟩

theorem encode_affordable (target : ∑ i ∈ S, d.a i = d.T) :
    d.plant.bill (d.output S) (d.trace S) ≤ d.budget :=
  d.full_affordable (d.encode S target) (d.full_choice S)

theorem first_required (v : Feasible d.plant w b) : 0 < w 0 := by
  have he := v.balance 0
  rw [Fin.val_zero, v.start, zero_add] at he
  have h : (0 : ℝ) < (d.plant.demand 0 : ℝ) := Nat.cast_pos.mpr (d.demand_pos 0)
  exact he.symm ▸ add_pos_of_pos_of_nonneg h (v.stock 1 (by omega))

theorem decode_output (v : Feasible d.plant w b)
    (cheap : d.plant.bill w b ≤ d.budget) : w = d.output (chosen w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hp := d.first_required v
    have h := (d.rigidity v cheap 0).resolve_left hp.ne'
    simpa [output] using h
  · rcases d.rigidity v cheap j.succ with h|h
    · have hn : j ∉ chosen w := by simp [chosen, h, paid]
      simp [output, h, hn]
    · have hp : 0 < w j.succ := h.symm ▸ Nat.cast_pos.mpr (d.cap_pos j.succ)
      have hy : j ∈ chosen w := mem_filter.mpr ⟨mem_univ _, paid_active.mpr hp⟩
      simpa [output, hy] using h

theorem decode (v : Feasible d.plant w b) (cheap : d.plant.bill w b ≤ d.budget) :
    ∑ i ∈ chosen w, d.a i = d.T := by
  have h := d.volume v
  rw [d.decode_output v cheap] at h
  unfold output at h
  rw [← Nat.cast_sum, Nat.cast_inj, choice_sum, Q] at h
  exact Nat.add_left_cancel h

theorem subset_iff : d.Yes ↔ Accepts d.plant d.budget := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨_,_,d.encode s hs,d.encode_affordable s hs⟩
  · rintro ⟨w,b,v,h⟩
    exact ⟨_,d.decode v h⟩

theorem subset_iff_bounded : d.Yes ↔ AcceptsBounded d.plant d.budget d.Q := by
  have h := unrestricted_eq_bounded d.plant d.budget
  rw [show ∑ i, d.plant.demand i = d.Q from d.demand_sum] at h
  exact d.subset_iff.trans h


/-- The chosen positions determine the entire physical stock history
through the horizon. Values beyond this horizon are immaterial. -/
theorem decode_stock (v : Feasible d.plant w b)
    (cheap : d.plant.bill w b ≤ d.budget) (k : ℕ) (hk : k ≤ n+2) :
    b k = d.trace (chosen w) k := by
  have h := v.ledger k hk
  rw [d.decode_output v cheap] at h
  unfold trace
  rw [h]
  exact (add_sub_cancel_left _ _).symm

/-- A bijection on finite production vectors. The selected indices are
remembered even for equal input items. -/
def productionEquiv :
    { S : Finset (Fin (n+1)) // ∑ i ∈ S, d.a i = d.T } ≃
    { w : Fin (n+2) → ℝ // ∃ b, Feasible d.plant w b ∧ d.plant.bill w b ≤ d.budget } where
  toFun S := ⟨d.output S.val, d.trace S.val, d.encode S.val S.property,
    d.encode_affordable S.val S.property⟩
  invFun w := ⟨chosen w.val, by
    obtain ⟨b, v, cheap⟩ := w.property
    exact d.decode v cheap⟩
  left_inv S := Subtype.ext (d.read_back S.val)
  right_inv w := by
    obtain ⟨b, v, cheap⟩ := w.property
    exact Subtype.ext (d.decode_output v cheap).symm

/-- A simple numeric bound on the encoding. The period count and all
data of the reduction are polynomial in one common magnitude. -/
def scale : ℕ := d.Q + d.lam + n + 4

theorem magnitude :
    d.Q ≤ d.scale ∧ d.F ≤ d.scale^3 ∧ d.C ≤ d.scale^4 ∧
    d.budget ≤ d.scale^5 ∧
    ∀ i, d.demand i ≤ d.scale ∧ d.cap i ≤ d.scale ∧ d.price i ≤ d.scale^4 := by
  have hA : d.A ≤ d.scale := by unfold scale Q; omega
  have hQ : d.Q ≤ d.scale := by unfold scale; omega
  have hN : d.lam + (n+4) ≤ d.scale := by unfold scale; omega
  have hL : d.L + 1 ≤ d.scale^2 := by
    have h1 := d.Q_gt
    have h2 : n+4 ≤ d.scale := by omega
    calc
      d.L + 1 ≤ (n+4)*d.Q := by unfold L; rw [Nat.succ_mul (n+3)]; omega
      _ ≤ d.scale*d.scale := Nat.mul_le_mul h2 hQ
      _ = _ := (sq _).symm
  have hF : d.F ≤ d.scale^3 := by
    rw [pow_succ, Nat.mul_comm (d.scale^2)]
    exact Nat.mul_le_mul hA hL
  have hC : d.C+(n+4) ≤ d.scale^4 := by
    have hpos : 0 < d.scale^3 := pow_pos (by omega) _
    calc
      _ ≤ d.lam*d.scale^3 + (n+4)*d.scale^3 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hF) (Nat.le_mul_of_pos_right _ hpos)
      _ = (d.lam+(n+4))*d.scale^3 := (Nat.add_mul _ _ _).symm
      _ ≤ d.scale*d.scale^3 := Nat.mul_le_mul_right _ hN
      _ = _ := by ring
  refine ⟨hQ,hF,by omega,?_,?_⟩
  · calc
      d.budget = (d.C+(n+4))*d.Q := by unfold budget L; ring
      _ ≤ d.scale^4*d.scale := Nat.mul_le_mul hC hQ
      _ = d.scale^5 := (pow_succ _ _).symm
  · intro i
    refine ⟨?_,(d.cap_le i).trans hA,?_⟩
    · unfold demand
      split <;> omega
    · exact le_trans (Nat.sub_le _ _) (by omega : d.C ≤ d.scale^4)

theorem marginal_drop (i : Fin (n+2)) :
    d.plant.quote i 0 = 0 ∧
    d.plant.quote i 1 = d.price i + d.F ∧
    (∀ j : ℕ, 1 ≤ j → d.plant.quote i (j+1) = d.plant.quote i j + d.price i) ∧
    d.plant.quote i 1 - d.plant.quote i 0 > d.plant.quote i 2 - d.plant.quote i 1 := by
  have hf := d.F_pos
  refine ⟨by simp [Plant.quote],by simp [Plant.quote, plant],?_,?_⟩
  · intro j hj
    have hne : j ≠ 0 := by omega
    simp only [Plant.quote, plant, Nat.mul_succ, Nat.succ_ne_zero, if_false, hne]
    omega
  · simp [Plant.quote, plant, Nat.mul_succ]
    omega

end Source

/-- The simultaneously restricted class of output instances. -/
def Restricted (p : Plant N) (lam : ℕ) : Prop :=
  2 ≤ lam ∧ 0 < p.setup ∧ Antitone p.limit ∧ Antitone p.fee ∧
  ∀ i, 0 < p.demand i ∧ 0 < p.limit i ∧ 0 < p.fee i ∧
    (p.setup : ℝ) / p.fee i ≤ 1 / ((lam : ℝ) - 1)

theorem reduction {n : ℕ} (d : Source n) :
    Restricted d.plant d.lam ∧
    (d.Yes ↔ Accepts d.plant d.budget) ∧
    (d.Yes ↔ AcceptsBounded d.plant d.budget d.Q) := by
  exact ⟨⟨d.lam_ge,d.F_pos,d.cap_order,d.price_order,
    fun i => ⟨d.demand_pos i,d.cap_pos i,d.price_pos i,d.small_ratio i⟩⟩,
    d.subset_iff,d.subset_iff_bounded⟩


/-! A finite, integer-only verifier shared by all instances of this class.

Only the finite certificate and the known input appear on the Boolean side.
Both upper bounds on the certificate entries are checked explicitly.
-/

namespace Certificate

def bill (p : Plant N) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) : ℕ :=
  (∑ i, a i) + (∑ i, p.quote i (a i)) + ∑ i : Fin N, b i.succ

def Valid (p : Plant N) (B : ℕ) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) : Prop :=
  b 0 = 0 ∧ b (Fin.last N) = 0 ∧
  (∀ i, a i ≤ p.limit i) ∧
  (∀ k, b k ≤ ∑ i, p.demand i) ∧
  (∀ i, b i.castSucc + a i = p.demand i + b i.succ) ∧
  bill p a b ≤ B

instance (p : Plant N) (B : ℕ) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) :
    Decidable (Valid p B a b) := by
  unfold Valid
  infer_instance

def verify (p : Plant N) (B : ℕ) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) : Bool :=
  decide (Valid p B a b)

def take (N : ℕ) (b : ℕ → ℕ) (i : Fin (N+1)) : ℕ := b i.val

def fill (b : Fin (N+1) → ℕ) (k : ℕ) : ℕ := if h : k ≤ N then b ⟨k,Nat.lt_succ_of_le h⟩ else 0

theorem fill_take (b : Fin (N+1) → ℕ) : take N (fill b) = b := by
  funext i
  exact dif_pos (Nat.le_of_lt_succ i.isLt)

theorem bill_eval (p : Plant N) (a : Fin N → ℕ) (b : ℕ → ℕ) :
    p.bill (fun i => (a i : ℝ)) (fun k => (b k : ℝ)) = (bill p a (take N b) : ℝ) := by
  simp [Plant.bill, holding, paid_nat, bill, take]

theorem verify_iff (p : Plant N) (B : ℕ) :
    Accepts p B ↔ ∃ a b, verify p B a b = true := by
  constructor
  · intro h
    obtain ⟨a,b,v,cap,stk,cost⟩ := (integer_acceptance p B).mp h
    refine ⟨a,take N b,decide_eq_true ?_⟩
    refine ⟨?_,?_,cap,fun i => stk _ (Nat.le_of_lt_succ i.isLt),?_,?_⟩
    · change b 0 = 0
      exact_mod_cast v.start
    · change b N = 0
      exact_mod_cast v.finish
    · intro i
      change b i.val + a i = p.demand i + b (i.val+1)
      exact_mod_cast v.balance i
    · rw [bill_eval] at cost
      exact Nat.cast_le.mp cost
  · rintro ⟨a,b,h⟩
    have v : Valid p B a b := of_decide_eq_true h
    obtain ⟨start,finish,cap,stk,eq,cost⟩ := v
    refine (integer_acceptance p B).mpr ⟨a,fill b,?_,cap,?_,?_⟩
    · refine ⟨?_,?_,fun i => Nat.cast_nonneg _,?_,fun k _ => Nat.cast_nonneg _,?_⟩
      · have hh : fill b 0 = b 0 := dif_pos (Nat.zero_le _)
        rw [hh, start, Nat.cast_zero]
      · have hh : fill b N = b (Fin.last N) := dif_pos le_rfl
        rw [hh, finish, Nat.cast_zero]
      · exact fun i => Nat.cast_le.mpr (cap i)
      · intro i
        have h1 : fill b i.val = b i.castSucc := dif_pos i.isLt.le
        have h2 : fill b (i.val+1) = b i.succ := dif_pos i.isLt
        rw [h1,h2]
        exact_mod_cast eq i
    · intro k hk
      rw [fill, dif_pos hk]
      exact stk _
    · rw [bill_eval, fill_take]
      exact Nat.cast_le.mpr cost

end Certificate

/-- An integer value attained by integer quantities in the physical model. -/
def Attained (p : Plant N) (k : ℕ) : Prop :=
  ∃ a : Fin N → ℕ, ∃ b : ℕ → ℕ,
    Feasible p (fun i => (a i : ℝ)) (fun t => (b t : ℝ)) ∧
    p.bill (fun i => (a i : ℝ)) (fun t => (b t : ℝ)) = (k : ℝ)

theorem Feasible.integer_below (v : Feasible p u s) :
    ∃ k : ℕ, Attained p k ∧ (k : ℝ) ≤ p.bill u s := by
  obtain ⟨a,b,w,_,_,cost⟩ := v.integer_witness
  have he := Certificate.bill_eval p a b
  exact ⟨_,⟨a,b,w,he⟩,he.symm.le.trans cost⟩

/-- The minimum over real schedules exists and is attained integrally. -/
theorem integer_minimum (h : ∃ u s, Feasible p u s) :
    ∃ k : ℕ, Attained p k ∧
      ∀ u s, Feasible p u s → (k : ℝ) ≤ p.bill u s := by
  classical
  obtain ⟨u,s,v⟩ := h
  obtain ⟨k,hk,_⟩ := v.integer_below
  have ex : ∃ k, Attained p k := ⟨k,hk⟩
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro w b valid
  obtain ⟨j,hj,hle⟩ := valid.integer_below
  exact (Nat.cast_le.mpr (Nat.find_min' ex hj)).trans hle

theorem Source.value_reduction {n : ℕ} (d : Source n) :
    ∃ k : ℕ, Attained d.plant k ∧
      (∀ w b, Feasible d.plant w b → (k : ℝ) ≤ d.plant.bill w b) ∧
      (d.Yes ↔ k ≤ d.budget) ∧ (¬d.Yes → d.budget + 1 ≤ k) := by
  obtain ⟨k,att,least⟩ := integer_minimum d.always_feasible
  have iff : d.Yes ↔ k ≤ d.budget := by
    rw [d.subset_iff]
    constructor
    · rintro ⟨w,b,v,h⟩
      exact Nat.cast_le.mp ((least w b v).trans h)
    · intro h
      obtain ⟨a,b,v,cost⟩ := att
      exact ⟨_,_,v,cost.le.trans (Nat.cast_le.mpr h)⟩
  exact ⟨k,att,least,iff,fun h => Nat.lt_of_not_ge (mt iff.mpr h)⟩


/-! Sorting only renumbers item positions. A finite exchange argument
proves existence of an admissible permutation without assuming a distinct
value at each position. The proof does not prescribe a sorting algorithm. -/

theorem pair_exchange {i j x y : ℕ} (hij : i < j) (hxy : x < y) :
    i*y + j*x < i*x + j*y := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hij
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hxy
  have h : i*x + (i+s+1)*(x+t+1) =
      i*(x+t+1) + (i+s+1)*x + (s+1)*(t+1) := by ring
  rw [h]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem decreasing_permutation (a : Fin N → ℕ) :
    ∃ π : Equiv.Perm (Fin N), Antitone (fun i => a (π i)) := by
  let score (π : Equiv.Perm (Fin N)) := ∑ i, i.val * a (π i)
  obtain ⟨π,_,best⟩ := exists_min_image univ score univ_nonempty
  refine ⟨π,?_⟩
  intro i j hij
  by_contra! h
  have hij' : i ≠ j := fun e => (ne_of_lt h) (congrArg (fun t => a (π t)) e)
  let τ := (Equiv.swap i j).trans π
  have hbest := best τ (mem_univ _)
  let f (t : Fin N) := t.val * a (π t)
  let g (t : Fin N) := t.val * a (τ t)
  have hj : j ∈ (univ : Finset (Fin N)).erase i :=
    mem_erase.mpr ⟨hij'.symm,mem_univ _⟩
  have eq : (∑ t ∈ (univ.erase i).erase j, f t) =
      ∑ t ∈ (univ.erase i).erase j, g t := by
    refine sum_congr rfl ?_
    intro t ht
    obtain ⟨htj,hti⟩ := mem_erase.mp ht
    have hne := (mem_erase.mp hti).1
    simp [g, f, τ, Equiv.swap_apply_of_ne_of_ne hne htj]
  change (∑ t, f t) ≤ ∑ t, g t at hbest
  rw [← add_sum_erase univ f (mem_univ i), ← add_sum_erase univ g (mem_univ i),
    ← add_sum_erase _ f hj, ← add_sum_erase _ g hj, eq, ← Nat.add_assoc,
    ← Nat.add_assoc] at hbest
  have hle : f i + f j ≤ g i + g j := Nat.le_of_add_le_add_right hbest
  have strict : g i + g j < f i + f j := by
    simpa [f,g,τ] using pair_exchange (show i.val < j.val from (lt_of_le_of_ne hij hij' : i < j)) h
  exact strict.not_ge hle

theorem permute_subset (a : Fin N → ℕ) (T : ℕ) (π : Equiv.Perm (Fin N)) :
    (∃ S : Finset (Fin N), ∑ i ∈ S, a i = T) ↔
    (∃ S : Finset (Fin N), ∑ i ∈ S, a (π i) = T) := by
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S.map π.symm.toEmbedding,?_⟩
    rw [sum_map]
    simpa using h
  · rintro ⟨S,h⟩
    exact ⟨S.map π.toEmbedding, by rw [sum_map]; exact h⟩

theorem arbitrary_input {n : ℕ} (a : Fin (n+1) → ℕ) (T lam : ℕ)
    (pa : ∀ i, 0 < a i) (pt : 0 < T) (ht : T ≤ ∑ i, a i) (hl : 2 ≤ lam) :
    ∃ (π : Equiv.Perm (Fin (n+1))) (d : Source n),
      (∀ i, d.a i = a (π i)) ∧ d.T = T ∧ d.lam = lam ∧
      Restricted d.plant lam ∧
      ((∃ S : Finset (Fin (n+1)), ∑ i ∈ S, a i = T) ↔ Accepts d.plant d.budget) ∧
      ((∃ S : Finset (Fin (n+1)), ∑ i ∈ S, a i = T) ↔
        AcceptsBounded d.plant d.budget d.Q) := by
  obtain ⟨π, sorted⟩ := decreasing_permutation a
  have hsum : T ≤ ∑ i, a (π i) := by rw [Equiv.sum_comp π a]; exact ht
  let d : Source n := ⟨fun i => a (π i), fun i => pa _, sorted,T,pt,hsum,lam,hl⟩
  obtain ⟨res,acc,bnd⟩ := reduction d
  have h : (∃ S : Finset (Fin (n+1)), ∑ i ∈ S, a i = T) ↔ d.Yes :=
    permute_subset a T π
  exact ⟨π,d,fun _ => rfl,rfl,rfl,res,h.trans acc,h.trans bnd⟩


/-- Magnitudes expressed directly in terms of a common binary exponent.
This counts the output data, independently of the method used for sorting. -/
theorem Source.binary_bound {n : ℕ} (d : Source n) (b : ℕ)
    (hn : n+4 ≤ 2^b) (ha : d.a 0 ≤ 2^b) (ht : d.T ≤ 2^b) (hl : d.lam ≤ 2^b) :
    d.Q ≤ 2^(b+2) ∧ d.F ≤ 2^((b+2)*3) ∧ d.budget ≤ 2^((b+2)*5) ∧
    ∀ i, d.demand i ≤ 2^(b+2) ∧ d.cap i ≤ 2^(b+2) ∧ d.price i ≤ 2^((b+2)*4) := by
  have hs : d.scale ≤ 2^(b+2) := by
    rw [pow_add]
    unfold scale Q A
    omega
  obtain ⟨hq,hf,_,hb,hrest⟩ := d.magnitude
  have powers (k : ℕ) : d.scale^k ≤ 2^((b+2)*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hs _
  refine ⟨hq.trans hs,hf.trans (powers 3),hb.trans (powers 5),?_⟩
  intro i
  obtain ⟨hx,hy,hz⟩ := hrest i
  exact ⟨hx.trans hs,hy.trans hs,hz.trans (powers 4)⟩

/-- One can also ask directly for a certificate using just integer arithmetic. -/
theorem Source.certificate_iff {n : ℕ} (d : Source n) :
    d.Yes ↔ ∃ a b, Certificate.verify d.plant d.budget a b = true :=
  d.subset_iff.trans (Certificate.verify_iff _ _)


/-! A stock table for the same decision problem.

One vector entry per possible integer stock. B+1 stands for every cost
above the budget B, including unreachability. The recurrence needs only the
last row. Its index counts are separate from execution-time claims.
-/

namespace Table

def total (p : Plant N) := ∑ i, p.demand i

abbrev Level (p : Plant N) := Fin (total p + 1)
abbrev Row (p : Plant N) := Vector ℕ (total p + 1)

def access (r : Row p) (x : Level p) : ℕ := r[x.val]

theorem access_ofFn (f : Level p → ℕ) (x : Level p) :
    access (p := p) (Vector.ofFn f) x = f x := by
  exact Vector.getElem_ofFn x.isLt

def charge (p : Plant N) (i : Fin N) (z y : ℕ) : ℕ := z + p.quote i z + y

def candidate (p : Plant N) (B : ℕ) (i : Fin N) (r : Row p) (x y : Level p) : ℕ :=
  let z := p.demand i + y.val - x.val
  if x.val ≤ p.demand i + y.val ∧ z ≤ p.limit i
    then access r x + charge p i z y.val else B+1

def next (p : Plant N) (B : ℕ) (i : Fin N) (r : Row p) : Row p :=
  Vector.ofFn fun y =>
    min (B+1) (univ.inf' univ_nonempty (fun x => candidate p B i r x y))

def rows (p : Plant N) (B : ℕ) : ℕ → Row p
  | 0 => Vector.ofFn (fun x => if x.val = 0 then 0 else B+1)
  | k+1 =>
    let r := rows p B k
    if h : k < N then next p B ⟨k,h⟩ r else r

def test (p : Plant N) (B : ℕ) : Bool :=
  decide (access (rows p B N) 0 ≤ B)

/-- Legal additional production for a pair of stocks is unique. -/
theorem next_iff (B : ℕ) (i : Fin N) (r : Row p) (y : Level p)
    {t : ℕ} (ht : t ≤ B) :
    access (next p B i r) y ≤ t ↔
    ∃ (x : Level p) (z : ℕ), z ≤ p.limit i ∧ x.val + z = p.demand i + y.val ∧
      access r x + charge p i z y.val ≤ t := by
  have hn : ¬B+1 ≤ t := by omega
  rw [next, access_ofFn, min_le_iff, or_iff_right hn, inf'_le_iff]
  constructor
  · rintro ⟨x,_,h⟩
    unfold candidate at h
    dsimp only at h
    split at h
    next ok =>
      exact ⟨x, _, ok.2, Nat.add_sub_of_le ok.1, h⟩
    next => exact (hn h).elim
  · rintro ⟨x,z,hz,he,h⟩
    have hx : x.val ≤ p.demand i + y.val := by omega
    have hd : p.demand i + y.val - x.val = z := by omega
    refine ⟨x,mem_univ _,?_⟩
    simp only [candidate, hd, if_pos (And.intro hx hz)]
    exact h

def Partial (p : Plant N) (k : ℕ) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) : Prop :=
  b 0 = 0 ∧ (∀ i, b i ≤ total p) ∧
  ∀ i : Fin N, i.val < k →
    a i ≤ p.limit i ∧ b i.castSucc + a i = p.demand i + b i.succ

def paidTo (p : Plant N) (k : ℕ) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) : ℕ :=
  ∑ i, if i.val < k then charge p i (a i) (b i.succ) else 0

theorem paid_all (p : Plant N) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) :
    paidTo p N a b = Certificate.bill p a b := by
  have h (i : Fin N) : i.val < N := i.isLt
  simp [paidTo, h, charge, Certificate.bill, sum_add_distrib]

theorem paid_next (p : Plant N) (i : Fin N) (a : Fin N → ℕ) (b : Fin (N+1) → ℕ) :
    paidTo p (i.val+1) a b = paidTo p i.val a b + charge p i (a i) (b i.succ) := by
  let f (j : Fin N) := charge p j (a j) (b j.succ)
  have h : ∀ j : Fin N, (if j.val < i.val+1 then f j else 0) =
      (if j.val < i.val then f j else 0) + (if j = i then f j else 0) := by
    intro j
    by_cases he : j = i
    · subst j
      simp
    rw [if_neg he, add_zero]
    have hne : j.val ≠ i.val := fun hz => he (Fin.ext hz)
    split_ifs <;> first | rfl | omega
  change (∑ j, if j.val < i.val + 1 then f j else 0) = _
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
  rfl


theorem extend (i : Fin N) {a : Fin N → ℕ} {b : Fin (N+1) → ℕ}
    (h : Partial p i.val a b) (y : Level p) (z : ℕ) (hz : z ≤ p.limit i)
    (he : b i.castSucc + z = p.demand i + y.val) :
    ∃ a' b', Partial p (i.val+1) a' b' ∧ b' i.succ = y.val ∧
      paidTo p (i.val+1) a' b' = paidTo p i.val a b + charge p i z y.val := by
  let a' (j : Fin N) := if j = i then z else a j
  let b' (r : Fin (N+1)) := if r.val = i.val+1 then y.val else b r
  have ha (j : Fin N) (hj : j.val < i.val) : a' j = a j :=
    if_neg (fun e => (ne_of_lt hj) (congrArg Fin.val e))
  have hb (r : Fin (N+1)) (hr : r.val ≤ i.val) : b' r = b r :=
    if_neg (by omega)
  have hc : a' i = z := if_pos rfl
  have hd : b' i.succ = y.val := if_pos rfl
  have sold : paidTo p i.val a' b' = paidTo p i.val a b := by
    refine sum_congr rfl ?_
    intro j _
    by_cases hj : j.val < i.val
    · rw [if_pos hj, if_pos hj, ha j hj, hb j.succ hj]
    rw [if_neg hj, if_neg hj]
  refine ⟨a',b',⟨?_,?_,?_⟩,hd,?_⟩
  · rw [hb 0 (Nat.zero_le _), h.1]
  · intro r
    unfold b'
    split
    · exact Nat.le_of_lt_succ y.isLt
    exact h.2.1 r
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with ht|ht
    · rw [ha j ht, hb j.castSucc ht.le, hb j.succ ht]
      exact h.2.2 j ht
    have eq : j = i := Fin.ext ht
    subst j
    rw [hc,hd,hb i.castSucc le_rfl]
    exact ⟨hz,he⟩
  rw [paid_next p i, sold, hc, hd]

theorem rows_iff (p : Plant N) (B k : ℕ) (hk : k ≤ N)
    (y : Level p) (t : ℕ) (ht : t ≤ B) :
    access (rows p B k) y ≤ t ↔
    ∃ a b, Partial p k a b ∧ b ⟨k,Nat.lt_succ_of_le hk⟩ = y.val ∧ paidTo p k a b ≤ t := by
  induction k generalizing y t with
  | zero =>
    rw [rows, access_ofFn]
    constructor
    · intro h
      have hy : y.val = 0 := by split at h <;> omega
      refine ⟨fun _ => 0,fun _ => 0,⟨rfl,fun _ => Nat.zero_le _,?_⟩,hy.symm,?_⟩
      · intro i hi
        omega
      · simp [paidTo]
    · rintro ⟨a,b,h,e,_⟩
      have hy : y.val = 0 := e.symm.trans h.1
      rw [if_pos hy]
      exact Nat.zero_le _
  | succ k ih =>
    let i : Fin N := ⟨k,hk⟩
    rw [rows]
    rw [dif_pos (show k < N from hk), next_iff B i _ _ ht]
    constructor
    · rintro ⟨x,z,hz,he,le⟩
      have hprev : access (rows p B k) x ≤ B :=
        le_trans (Nat.le_add_right _ _) (le.trans ht)
      obtain ⟨a,b,hist,atx,cost⟩ :=
        (ih (Nat.le_of_lt hk) x _ hprev).mp le_rfl
      have eq : b i.castSucc + z = p.demand i + y.val := by
        exact (congrArg (fun v => v+z) atx).trans he
      obtain ⟨a',b',part,aty,step⟩ := extend i hist y z hz eq
      exact ⟨a',b',part,aty,le_trans step.le ((Nat.add_le_add_right cost _).trans le)⟩
    · rintro ⟨a,b,hist,aty,cost⟩
      let x : Level p := ⟨b i.castSucc, Nat.lt_succ_of_le (hist.2.1 _)⟩
      have prev : Partial p k a b :=
        ⟨hist.1, hist.2.1, fun j hj => hist.2.2 j (by omega)⟩
      have hs : b i.succ = y.val := aty
      rw [paid_next p i, hs] at cost
      have bound : paidTo p k a b ≤ B :=
        le_trans (Nat.le_add_right _ _) (cost.trans ht)
      have prevCost := (ih (Nat.le_of_lt hk) x _ bound).mpr ⟨a,b,prev,rfl,le_rfl⟩
      obtain ⟨hz,he⟩ := hist.2.2 i (Nat.lt_succ_self k)
      rw [hs] at he
      exact ⟨x, a i, hz, he, (Nat.add_le_add_right prevCost _).trans cost⟩


theorem threshold_iff (p : Plant N) (B t : ℕ) (ht : t ≤ B) :
    access (rows p B N) 0 ≤ t ↔ Accepts p t := by
  rw [rows_iff p B N le_rfl _ _ ht, Certificate.verify_iff]
  constructor
  · rintro ⟨a,b,h,finish,cost⟩
    rw [paid_all] at cost
    exact ⟨a,b,decide_eq_true ⟨h.1,finish,fun i => (h.2.2 i i.isLt).1,
      h.2.1,fun i => (h.2.2 i i.isLt).2,cost⟩⟩
  · rintro ⟨a,b,h⟩
    have v : Certificate.Valid p t a b := of_decide_eq_true h
    obtain ⟨start,finish,cap,stk,eq,cost⟩ := v
    refine ⟨a,b,⟨start,stk,fun i _ => ⟨cap i,eq i⟩⟩,finish,?_⟩
    rw [paid_all]
    exact cost

theorem test_iff (p : Plant N) (B : ℕ) :
    test p B = true ↔ Accepts p B := by
  rw [test, decide_eq_true_eq, threshold_iff p B B le_rfl]

theorem test_bounded_iff (p : Plant N) (B : ℕ) :
    test p B = true ↔ AcceptsBounded p B (total p) :=
  (test_iff p B).trans (unrestricted_eq_bounded p B)

/-- A finite upper bound for every feasible plan suffices for optimization. -/
def ceilingBudget (p : Plant N) : ℕ :=
  total p + (∑ i, p.quote i (p.limit i)) + N * total p

theorem budget_bound (v : Feasible p u s) :
    p.bill u s ≤ (ceilingBudget p : ℝ) := by
  have charge_le : ∑ i, p.quote i (paid (u i)) ≤ ∑ i, p.quote i (p.limit i) :=
    sum_le_sum (fun i _ => p.quote_mono i (v.permissions i))
  rw [Plant.bill, v.total, ceilingBudget, Nat.cast_add, Nat.cast_add]
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr charge_le)) v.holding_bound

def result (p : Plant N) : ℕ := access (rows p (ceilingBudget p) N) 0

theorem optimum (p : Plant N) (ex : ∃ u s, Feasible p u s) :
    Attained p (result p) ∧ ∀ u s, Feasible p u s → (result p : ℝ) ≤ p.bill u s := by
  obtain ⟨k,att,least⟩ := integer_minimum ex
  obtain ⟨a,b,v,e⟩ := att
  have hk := Nat.cast_le.mp (e.symm.le.trans (budget_bound v))
  have h1 : result p ≤ k := (threshold_iff p _ k hk).mpr ⟨_,_,v,e.le⟩
  have h2 : k ≤ result p := by
    obtain ⟨w,c,ok,le⟩ := (threshold_iff p _ (result p) (h1.trans hk)).mp le_rfl
    exact Nat.cast_le.mp ((least w c ok).trans le)
  rw [Nat.le_antisymm h1 h2]
  exact ⟨⟨a,b,v,e⟩,least⟩

/-- The combinatorial size of the dense stock-pair transition domain.
This theorem counts candidates and does not model a compiler or a machine. -/
theorem transition_count (p : Plant N) :
    Fintype.card (Fin N × Level p × Level p) = N * (total p + 1)^2 := by
  simp [Level, sq]

end Table

theorem Source.table_iff {n : ℕ} (d : Source n) :
    Table.test d.plant d.budget = true ↔ d.Yes :=
  (Table.test_iff _ _).trans d.subset_iff.symm

/-- The actual minimum returned by the integer table separates the two
cases of the positive-input reduction for real production. -/
theorem Source.result_iff {n : ℕ} (d : Source n) :
    d.Yes ↔ Table.result d.plant ≤ d.budget := by
  obtain ⟨⟨a,b,v,e⟩,least⟩ := Table.optimum d.plant d.always_feasible
  rw [d.subset_iff]
  constructor
  · rintro ⟨w,c,ok,cost⟩
    exact Nat.cast_le.mp ((least w c ok).trans cost)
  · intro h
    exact ⟨_,_,v,e.le.trans (Nat.cast_le.mpr h)⟩

end Charge.Surcharge
end

