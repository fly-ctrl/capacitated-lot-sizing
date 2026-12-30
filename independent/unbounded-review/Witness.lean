import Pivot
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Perm

/-!
Matching physical schedules for the exact closed-box formula.

A schedule specifies the stocks. Inventory balance determines each production
quantity uniquely. The unperturbed objective uses the resulting quantities,
including unit production, setups for strictly positive production and the
left holding terms. Padding may carry inventory into the main segment.

Main vertices and targets are numbered from zero in Lean. Right index zero
is the terminal vertex E. The paper's target j is represented by j-1 : Fin m.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace Charge.Unbounded.Witness

variable {m r : ℕ} {x : Fin m → ℝ} {π : Equiv.Perm (Fin m)}

def y (j : Fin (m+1)) : ℝ := offset (4*sigma m) (epsilon m) j
def weight (j : Fin (m+1)) : ℝ := fee (4*sigma m) (epsilon m) j
def edgeFee (m t : ℕ) : ℝ := potential leftIndex rightIndex (weight (m:=m)) (t+1)

structure Box (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : Prop where
  pos : 0 < m
  lo : ∀ i, 4*((i.val : ℝ)+1)*sigma m - sigma m ≤ x (π i)
  hi : ∀ i, x (π i) ≤ 4*((i.val : ℝ)+1)*sigma m + epsilon m

theorem y_succ (i : Fin m) :
    y i.succ = 4*((i.val : ℝ)+1)*sigma m + epsilon m := by
  simp only [y, offset, coordinate, Fin.val_succ, if_neg (Nat.succ_ne_zero _),
    Nat.cast_add, Nat.cast_one]
  ring

@[simp] theorem y_zero (m : ℕ) : y (m:=m) 0 = 0 := by simp [y,offset,coordinate]

theorem sigma_pos (hm : 0 < m) : 0 < sigma m := by
  linarith [(actual_spacing hm).pos]

theorem sigma_bound (hm : 0 < m) : 4*sigma m ≤ 1 := by
  linarith [(actual_spacing hm).unit,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sigma_pos hm).le]

theorem y_pos (hm : 0 < m) (i : Fin m) : 0 < y i.succ := by
  rw [y_succ]
  linarith [(actual_spacing hm).ep, sigma_pos hm,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) (sigma_pos hm).le]

theorem y_upper (hm : 0 < m) (j : Fin (m+1)) : y j < 1 :=
  (actual_spacing hm).weights.hi j

theorem Box.target (h : Box x π) (j : Fin m) : x (π j) ≤ y j.succ := by
  rw [y_succ]
  exact h.hi j

theorem Box.lower (h : Box x π) (i : Fin m) : 3*sigma m ≤ x i := by
  obtain ⟨j,rfl⟩ := π.surjective i
  linarith [h.lo j, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) (sigma_pos h.pos).le]

theorem Box.upper (h : Box x π) (i : Fin m) : x i + sigma m ≤ 1 := by
  obtain ⟨j,rfl⟩ := π.surjective i
  have hj : (j.val : ℝ)+1 ≤ m := by exact_mod_cast (show j.val+1 ≤ m from j.isLt)
  linarith [h.hi j, mul_le_mul_of_nonneg_right hj (sigma_pos h.pos).le,
    (actual_spacing h.pos).unit, epsilon_small h.pos, sigma_pos h.pos]

theorem Box.pos_x (h : Box x π) (i : Fin m) : 0 < x i := by
  linarith [h.lower i, sigma_pos h.pos]

theorem Box.lt_one (h : Box x π) (i : Fin m) : x i < 1 := by
  linarith [h.upper i, sigma_pos h.pos]

theorem Box.apart (h : Box x π) {i j : Fin m} (lt : i < j) :
    y i.succ + sigma m ≤ x (π j) := by
  rw [y_succ]
  have step : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by
    exact_mod_cast (show i.val+1 ≤ j.val from lt)
  linarith [mul_le_mul_of_nonneg_right step (sigma_pos h.pos).le, h.lo j,
    epsilon_small h.pos, sigma_pos h.pos]

theorem Box.rank (h : Box x π) : StrictMono (fun i => x (π i)) := by
  intro i j lt
  change x (π i) < x (π j)
  linarith [h.apart lt, h.target i, sigma_pos h.pos]

theorem Box.gap (h : Box x π) (i k : Fin m) (lt : x i < x k) :
    x i + sigma m ≤ x k := by
  obtain ⟨j,rfl⟩ := π.surjective i
  obtain ⟨l,rfl⟩ := π.surjective k
  have step : j < l := h.rank.lt_iff_lt.mp lt
  linarith [h.apart step, h.target j]

/-- The actual offset array, alternating positive and zero coordinates. -/
def vertex (x : Fin m → ℝ) (t : ℕ) : ℝ :=
  if t%2 = 1 then 0 else
  if a : t/2 < m then x ⟨t/2,a⟩ else
  if b : t/2-m < m then y (Fin.succ (⟨t/2-m,b⟩ : Fin m)) else 0

theorem vertex_odd (x : Fin m → ℝ) {t : ℕ} (odd : t%2 = 1) :
    vertex x t = 0 := by rw [vertex, if_pos odd]

@[simp] theorem vertex_left (x : Fin m → ℝ) (i : Fin m) :
    vertex x (leftIndex i) = x i := by
  unfold vertex leftIndex
  rw [if_neg (by omega),dif_pos (by omega)]
  congr 1
  ext
  simp

@[simp] theorem vertex_right (hm : 0 < m) (x : Fin m → ℝ) (j : Fin (m+1)) :
    vertex x (rightIndex j) = y j := by
  cases j using Fin.cases with
  | zero =>
    rw [y_zero]
    apply vertex_odd
    simp [rightIndex]
    omega
  | succ i =>
    unfold vertex
    simp only [rightIndex, Fin.val_succ, if_neg (Nat.succ_ne_zero _)]
    rw [if_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
    congr 2
    ext
    simp only
    omega

theorem vertex_end (hm : 0 < m) (x : Fin m → ℝ) : vertex x (4*m-1) = 0 :=
  vertex_odd x (by omega)

theorem even_vertex {t : ℕ} (lt : t < 4*m) (even : t%2 = 0) :
    (∃ i : Fin m, t = leftIndex i) ∨ (∃ j : Fin m, t = rightIndex j.succ) := by
  by_cases left : t < 2*m
  · left
    refine ⟨⟨t/2,by omega⟩,?_⟩
    unfold leftIndex
    simp only
    omega
  · right
    refine ⟨⟨t/2-m,by omega⟩,?_⟩
    simp only [rightIndex, Fin.val_succ, if_neg (Nat.succ_ne_zero _)]
    omega

theorem Box.vertex_even (h : Box x π) {t : ℕ} (lt : t < 4*m) (even : t%2 = 0) :
    0 < vertex x t ∧ vertex x t < 1 := by
  rcases even_vertex lt even with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [vertex_left]
    exact ⟨h.pos_x i,h.lt_one i⟩
  · rw [vertex_right h.pos]
    exact ⟨y_pos h.pos j,y_upper h.pos _⟩

theorem Box.vertex_bounds (h : Box x π) {t : ℕ} (lt : t < 4*m) :
    0 ≤ vertex x t ∧ vertex x t < 1 := by
  by_cases e : t%2 = 0
  · exact ⟨(h.vertex_even lt e).1.le,(h.vertex_even lt e).2⟩
  · rw [vertex_odd x (by omega)]
    norm_num


def stop (q : ℝ) : ℤ := if 0 < q then 0 else 1
def closed (x : Fin m → ℝ) (t : ℕ) : ℤ := if 0 < vertex x t then 1 else 0
def demand (x : Fin m → ℝ) (t : ℕ) : ℝ :=
  1 - (closed x t : ℝ) + vertex x t - vertex x (t+1)
def padDemand (m : ℕ) : ℝ := 1 - sigma m/4

theorem Box.demand_bounds (h : Box x π) {t : ℕ} (ht : t+1 < 4*m) :
    0 < demand x t ∧ demand x t < 1 := by
  unfold demand closed
  by_cases e : t%2 = 0
  · have a := h.vertex_even (t:=t) (by omega) e
    rw [if_pos a.1, vertex_odd x (t:=t+1) (by omega)]
    simpa using a
  · have a := h.vertex_even (t:=t+1) ht (by omega)
    rw [vertex_odd x (t:=t) (by omega)]
    norm_num
    constructor <;> linarith [a.1,a.2]

theorem pad_bounds (hm : 0 < m) : sigma m < padDemand m ∧ padDemand m < 1 := by
  unfold padDemand
  constructor <;> linarith [sigma_pos hm,sigma_bound hm]

/-- Stock parametrization. pad t is stock after the first t padding periods.
main t is end stock at main vertex t, with vertex zero the first main period. -/
structure Schedule where
  pad : ℕ → ℝ
  main : ℕ → ℝ

namespace Schedule

def padQ (p : Schedule) (m t : ℕ) := padDemand m + p.pad (t+1) - p.pad t
def firstQ (p : Schedule) (m r : ℕ) := sigma m + p.main 0 - p.pad r
def edgeQ (p : Schedule) (x : Fin m → ℝ) (t : ℕ) :=
  demand x t + p.main (t+1) - p.main t

/-- Feasibility with no stock limit and exact stock balance, including both
endpoints. There is no integrality or full-batch condition on production. -/
structure Feasible (p : Schedule) (x : Fin m → ℝ) (r : ℕ) : Prop where
  initial : p.pad 0 = 0
  terminal : p.main (4*m-1) = 0
  padNN : ∀ t, t ≤ r → 0 ≤ p.pad t
  mainNN : ∀ t, t < 4*m → 0 ≤ p.main t
  padCap : ∀ t, t < r → 0 ≤ p.padQ m t ∧ p.padQ m t ≤ 1
  firstCap : 0 ≤ p.firstQ m r ∧ p.firstQ m r ≤ 1
  edgeCap : ∀ t, t+1 < 4*m → 0 ≤ p.edgeQ x t ∧ p.edgeQ x t ≤ 1

def Small (p : Schedule) (m r : ℕ) : Prop :=
  (∀ t, t ≤ r → p.pad t < 1) ∧ (∀ t, t < 4*m → p.main t < 1)

def output (p : Schedule) (x : Fin m → ℝ) (r : ℕ) : ℝ :=
  (∑ t ∈ range r, p.padQ m t) + p.firstQ m r +
    ∑ t ∈ range (4*m-1), p.edgeQ x t

def charge (fee q : ℝ) := if 0 < q then fee else 0

def setups (p : Schedule) (x : Fin m → ℝ) (r : ℕ) : ℝ :=
  (∑ t ∈ range r, charge 1 (p.padQ m t)) + charge 1 (p.firstQ m r) +
    ∑ t ∈ range (4*m-1), charge (edgeFee m t) (p.edgeQ x t)

def holding (p : Schedule) (m : ℕ) : ℝ :=
  ∑ i : Fin m, (1+epsilon m) * p.main (leftIndex i)

def cost (p : Schedule) (x : Fin m → ℝ) (r : ℕ) : ℝ :=
  p.output x r + p.setups x r + p.holding m

variable {p : Schedule}

theorem Feasible.pad_upper (a : p.Feasible x r) {t : ℕ} (ht : t ≤ r) :
    p.pad t ≤ (t : ℝ) * (sigma m/4) := by
  induction t with
  | zero => simp [a.initial]
  | succ t ih =>
    have h := (a.padCap t ht).2
    unfold padQ padDemand at h
    push_cast
    linarith [ih (by omega)]

theorem Feasible.pad_lt (a : p.Feasible x r) (hm : 0 < m) (hr : r ≤ 3)
    {t : ℕ} (ht : t ≤ r) : p.pad t < sigma m := by
  have h3 : (t : ℝ) ≤ 3 := by exact_mod_cast (show t ≤ 3 by omega)
  linarith [a.pad_upper ht,mul_le_mul_of_nonneg_right h3 (sigma_pos hm).le,
    sigma_pos hm]

theorem Feasible.pad_open (a : p.Feasible x r) (hm : 0 < m) (hr : r ≤ 3)
    {t : ℕ} (ht : t < r) : 0 < p.padQ m t := by
  unfold padQ
  linarith [a.pad_lt hm hr ht.le, (pad_bounds hm).1, a.padNN (t+1) ht]

theorem Feasible.first_open (a : p.Feasible x r) (hm : 0 < m) (hr : r ≤ 3) :
    0 < p.firstQ m r := by
  unfold firstQ
  linarith [a.pad_lt hm hr (le_refl r), a.mainNN 0 (by omega)]

theorem Feasible.fixed_output (a : p.Feasible x r) :
    p.output x r = (∑ _ ∈ range r, padDemand m) + sigma m +
      ∑ t ∈ range (4*m-1), demand x t := by
  have sum (v d : ℕ → ℝ) (n : ℕ) :
      (∑ t ∈ range n, (d t + v (t+1) - v t)) =
        (∑ t ∈ range n, d t) + (v n - v 0) := by
    simp_rw [add_sub_assoc]
    rw [sum_add_distrib, sum_range_sub]
  unfold output padQ firstQ edgeQ
  rw [sum p.pad (fun _ => padDemand m) r, sum p.main (demand x) (4*m-1),
      a.initial, a.terminal]
  ring


theorem Feasible.setup_formula (a : p.Feasible x r) (hm : 0 < m) (hr : r ≤ 3) :
    p.setups x r = (r : ℝ) + 1 +
      ∑ t ∈ range (4*m-1), charge (edgeFee m t) (p.edgeQ x t) := by
  have pads : (∑ t ∈ range r, charge 1 (p.padQ m t)) = (r : ℝ) := by
    calc
      _ = ∑ _ ∈ range r, (1 : ℝ) := by
        apply sum_congr rfl
        intro t mem
        exact if_pos (a.pad_open hm hr (mem_range.mp mem))
      _ = _ := by simp
  unfold setups
  rw [pads,charge,if_pos (a.first_open hm hr)]

def base (x : Fin m → ℝ) : Schedule where
  pad _ := 0
  main := vertex x

theorem base_edge (x : Fin m → ℝ) (t : ℕ) :
    (base x).edgeQ x t = 1 - (closed x t : ℝ) := by
  simp only [base,edgeQ,demand]
  ring

theorem base_stop (x : Fin m → ℝ) (t : ℕ) :
    stop ((base x).edgeQ x t) = closed x t := by
  rw [base_edge]
  unfold closed stop
  split <;> norm_num

theorem base_feasible (h : Box x π) (r : ℕ) : (base x).Feasible x r := by
  have hm := h.pos
  let first : Fin m := ⟨0,hm⟩
  have hu : vertex x 0 = x first := vertex_left x first
  refine ⟨rfl,vertex_end hm x,fun _ _ => le_rfl,
    fun _ lt => (h.vertex_bounds lt).1,?_,?_,?_⟩
  · intro t _
    simp only [base,padQ,add_zero,sub_zero]
    exact ⟨(sigma_pos hm).le.trans (pad_bounds hm).1.le,(pad_bounds hm).2.le⟩
  · simp only [firstQ,base,hu,sub_zero]
    constructor <;> linarith [h.upper first,h.pos_x first,sigma_pos hm]
  · intro t _
    rw [base_edge]
    unfold closed
    split <;> norm_num

theorem base_small (h : Box x π) (r : ℕ) : (base x).Small m r :=
  ⟨fun _ _ => zero_lt_one, fun _ lt => (h.vertex_bounds lt).2⟩

/-- Label recursion for any chosen additive origin. -/
def Increments (p : Schedule) (x : Fin m → ℝ) (z : ℕ → ℤ) : Prop :=
  ∀ t, t+1 < 4*m → z (t+1) = z t + stop (p.edgeQ x t) - closed x t

def prefixLabel (p : Schedule) (x : Fin m → ℝ) (t : ℕ) : ℤ :=
  ∑ v ∈ range t, (stop (p.edgeQ x v) - closed x v)

theorem valid_prefix (p : Schedule) (x : Fin m → ℝ) :
    p.Increments x (p.prefixLabel x) := by
  intro t _
  rw [prefixLabel, sum_range_succ, prefixLabel, add_sub_assoc]

/-- Convert any physical schedule to the edge representation used by Pivot. -/
def Feasible.asPath (a : p.Feasible x r) (hm : 0 < m) (z : ℕ → ℤ)
    (hz : p.Increments x z) :
    Path (4*m) leftIndex rightIndex x y where
  stock := p.main
  u := vertex x
  z := z
  b := closed x
  e t := stop (p.edgeQ x t)
  prod := p.edgeQ x
  demand := demand x
  hL := by intro i; unfold leftIndex; omega
  hR := right_before hm
  lr := by
    intro i j
    apply le_trans _ (right_after hm j)
    unfold leftIndex
    omega
  lval := vertex_left x
  rval := vertex_right hm x
  stock_nn := a.mainNN
  dz := hz
  cap := by
    intro t ht
    have cap := (a.edgeCap t ht).2
    unfold stop
    split
    · simpa using cap
    · rename_i h
      simpa using le_of_not_gt h
  balance := by intro t _; unfold edgeQ; ring
  req := by intro t _; rfl

private theorem charge_sub (f q q₀ : ℝ) :
    charge f q - charge f q₀ = f * ((stop q₀ : ℝ) - stop q) := by
  unfold charge stop
  split_ifs <;> push_cast <;> ring

theorem Feasible.setup_diff (a : p.Feasible x r) (h : Box x π) (hr : r ≤ 3)
    (z : ℕ → ℤ) (hz : p.Increments x z) :
    p.setups x r - (base x).setups x r =
      (a.asPath h.pos z hz).setups weight := by
  have h0 := base_feasible h r
  have eq : edgeFee m (4*m-1) = 0 := by
    unfold edgeFee
    rw [show 4*m-1+1 = 4*m by have := h.pos; omega]
    exact potential_last (fun i => by unfold leftIndex; omega)
      (right_before h.pos) (actual_spacing h.pos).weights.total
  rw [a.setup_formula h.pos hr, h0.setup_formula h.pos hr, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
  change _ = ∑ t ∈ range (4*m), edgeFee m t *
    ((closed x t : ℝ) - stop (p.edgeQ x t))
  let f := fun t => edgeFee m t * ((closed x t : ℝ) - stop (p.edgeQ x t))
  have last : (∑ t ∈ range (4*m), f t) = ∑ t ∈ range (4*m-1), f t := by
    have s := sum_range_succ f (4*m-1)
    rw [show 4*m-1+1 = 4*m by have := h.pos; omega] at s
    simpa only [f,eq,zero_mul,add_zero] using s
  apply Eq.trans _ last.symm
  apply sum_congr rfl
  intro t _
  rw [charge_sub, base_stop]

theorem Feasible.cost_diff (a : p.Feasible x r) (h : Box x π) (hr : r ≤ 3)
    (z : ℕ → ℤ) (hz : p.Increments x z) :
    p.cost x r - (base x).cost x r =
      (a.asPath h.pos z hz).difference (epsilon m) weight := by
  rw [cost, cost, a.fixed_output, (base_feasible h r).fixed_output,
      Path.difference, ← a.setup_diff h hr z hz]
  simp only [holding,Feasible.asPath, base, vertex_left, mul_sub, Finset.sum_sub_distrib]
  ring


end Schedule

/-! A finite suffix maximum with a witness in the suffix.
The convention at indices outside [0,n) is irrelevant. -/

private theorem suffix_exists {n t : ℕ} (f : ℕ → ℝ) (ht : t < n) :
    ∃ k, t ≤ k ∧ k < n ∧ ∀ l, t ≤ l → l < n → f l ≤ f k := by
  let s := (range n).filter (fun l => t ≤ l)
  have mem : t ∈ s := mem_filter.mpr ⟨mem_range.mpr ht,le_refl _⟩
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image s f ⟨t,mem⟩
  refine ⟨k,(mem_filter.mp hk).2,mem_range.mp (mem_filter.mp hk).1,?_⟩
  intro l htl hln
  exact h l (mem_filter.mpr ⟨mem_range.mpr hln,htl⟩)

def suffix (n : ℕ) (f : ℕ → ℝ) (t : ℕ) : ℝ :=
  if ht : t < n then f (Classical.choose (suffix_exists f ht)) else 0

variable {n t k : ℕ} {f : ℕ → ℝ}

theorem suffix_mem (f : ℕ → ℝ) (ht : t < n) :
    ∃ k, t ≤ k ∧ k < n ∧ suffix n f t = f k := by
  have h := Classical.choose_spec (suffix_exists f ht)
  exact ⟨_,h.1,h.2.1, by rw [suffix,dif_pos ht]⟩

theorem le_suffix (f : ℕ → ℝ) (tk : t ≤ k) (kn : k < n) :
    f k ≤ suffix n f t := by
  rw [suffix,dif_pos (tk.trans_lt kn)]
  exact (Classical.choose_spec (suffix_exists f (tk.trans_lt kn))).2.2 k tk kn

theorem suffix_le {c : ℝ} (ht : t < n) (h : ∀ k, t ≤ k → k < n → f k ≤ c) :
    suffix n f t ≤ c := by
  obtain ⟨k,tk,kn,e⟩ := suffix_mem f ht
  exact e.trans_le (h k tk kn)

theorem suffix_step (f : ℕ → ℝ) (ht : t+1 < n) :
    suffix n f t = max (f t) (suffix n f (t+1)) := by
  have tn : t < n := by omega
  apply le_antisymm
  · apply suffix_le tn
    intro k tk kn
    rcases eq_or_lt_of_le tk with eq|lt
    · subst k
      exact le_max_left _ _
    · exact (le_suffix f (show t+1 ≤ k from lt) kn).trans (le_max_right _ _)
  · apply max_le (le_suffix f le_rfl tn)
    apply suffix_le ht
    intro k tk kn
    exact le_suffix f (by omega) kn

/-! The pivot is an arbitrary target j. Its cut is x (π j). -/

def mark (x : Fin m → ℝ) (cut : ℝ) (t : ℕ) : ℤ :=
  if cut ≤ vertex x t then 1 else 0

def adjusted (x : Fin m → ℝ) (cut : ℝ) (t : ℕ) : ℝ :=
  (mark x cut t : ℝ) - vertex x t

def M (x : Fin m → ℝ) (cut : ℝ) := suffix (4*m) (adjusted x cut)

def stock (x : Fin m → ℝ) (cut : ℝ) (t : ℕ) : ℝ :=
  vertex x t - (mark x cut t : ℝ) + M x cut t

def off (x : Fin m → ℝ) (cut : ℝ) (t : ℕ) : ℤ :=
  closed x t + mark x cut (t+1) - mark x cut t

def plan (x : Fin m → ℝ) (cut : ℝ) : Schedule where
  pad _ := 0
  main := stock x cut

theorem mark_zero {u : ℝ} (hu : 0 < u) (e : vertex x t = 0) :
    mark x u t = 0 := by simp [mark,e,not_le.mpr hu]

theorem mark_one {u : ℝ} (e : u ≤ vertex x t) :
    mark x u t = 1 := if_pos e

theorem mark_cases (x : Fin m → ℝ) (u : ℝ) (t : ℕ) :
    mark x u t = 0 ∨ mark x u t = 1 := by unfold mark; split <;> simp

theorem Box.off_binary (h : Box x π) {u : ℝ} (hu : 0 < u) (ht : t+1 < 4*m) :
    off x u t = 0 ∨ off x u t = 1 := by
  unfold off closed
  by_cases even : t%2 = 0
  · have v := (h.vertex_even (t:=t) (by omega) even).1
    have next := vertex_odd x (t:=t+1) (by omega)
    rw [if_pos v, mark_zero hu next]
    have := mark_cases x u t
    omega
  · have here := vertex_odd x (t:=t) (by omega)
    rw [mark_zero hu here,here,if_neg (lt_irrefl (0 : ℝ))]
    simpa using mark_cases x u (t+1)

theorem M_bounds (h : Box x π) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (ht : t < 4*m) : 0 ≤ M x u t ∧ M x u t ≤ 1-u := by
  have e := vertex_end h.pos x
  have e0 : adjusted x u (4*m-1) = 0 := by simp [adjusted,e,mark_zero hu e]
  constructor
  · have bound := le_suffix (adjusted x u) (show t ≤ 4*m-1 by omega)
      (show 4*m-1 < 4*m by omega)
    rw [e0] at bound
    exact bound
  · apply suffix_le ht
    intro k _ kn
    have a := (h.vertex_bounds kn).1
    unfold adjusted mark
    split <;> push_cast <;> linarith

theorem stock_nn (x : Fin m → ℝ) (u : ℝ) (ht : t < 4*m) :
    0 ≤ stock x u t := by
  have ge := le_suffix (adjusted x u) (le_refl t) ht
  unfold stock M
  unfold adjusted at *
  linarith

theorem stock_lt (h : Box x π) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (ht : t < 4*m) : stock x u t < 1 := by
  have ge := (M_bounds h hu hu' ht).2
  have hi := (h.vertex_bounds ht).2
  unfold stock
  by_cases e : u ≤ vertex x t
  · rw [mark_one e,Int.cast_one]
    linarith
  · rw [mark, if_neg e, Int.cast_zero]
    linarith

theorem stock_terminal (h : Box x π) {u : ℝ} (hu : 0 < u) :
    stock x u (4*m-1) = 0 := by
  have hlt : 4*m-1 < 4*m := by have := h.pos; omega
  obtain ⟨l,lo,hi,attain⟩ := suffix_mem (adjusted x u) hlt
  have e := vertex_end h.pos x
  have eq : l = 4*m-1 := by omega
  rw [eq] at attain
  simp [stock,M,attain,adjusted,mark_zero hu e,e]

theorem reverse_stock (x : Fin m → ℝ) (u : ℝ) (ht : t+1 < 4*m) :
    stock x u t = max 0
      (stock x u (t+1) + demand x t - (1 - (off x u t : ℝ))) := by
  unfold stock M
  rw [suffix_step (adjusted x u) ht]
  rw [← max_add_add_left]
  congr 1
  · unfold adjusted
    ring
  · unfold demand off
    push_cast
    ring


theorem plan_edge (x : Fin m → ℝ) (u : ℝ) (ht : t+1 < 4*m) :
    (plan x u).edgeQ x t =
      min (1 - (off x u t : ℝ)) (stock x u (t+1) + demand x t) := by
  change demand x t + stock x u (t+1) - stock x u t = _
  rw [reverse_stock x u ht]
  rcases le_total (stock x u (t+1) + demand x t) (1 - (off x u t : ℝ)) with le|ge
  · rw [max_eq_left (by linarith), min_eq_right le]
    ring
  · rw [max_eq_right (by linarith), min_eq_left ge]
    ring

theorem plan_stop (h : Box x π) {u : ℝ} (hu : 0 < u) (ht : t+1 < 4*m) :
    stop ((plan x u).edgeQ x t) = off x u t := by
  have pos : 0 < stock x u (t+1) + demand x t :=
    add_pos_of_nonneg_of_pos (stock_nn x u ht) (h.demand_bounds ht).1
  rw [plan_edge x u ht]
  unfold stop
  rcases h.off_binary hu ht with shut|openEdge
  · rw [shut,Int.cast_zero,sub_zero,if_pos (lt_min zero_lt_one pos)]
  · rw [openEdge,Int.cast_one,sub_self,min_eq_left pos.le,if_neg (lt_irrefl _)]

theorem plan_cap (h : Box x π) {u : ℝ} (hu : 0 < u) (ht : t+1 < 4*m) :
    0 ≤ (plan x u).edgeQ x t ∧ (plan x u).edgeQ x t ≤ 1 := by
  have pos := add_nonneg (stock_nn x u ht) (h.demand_bounds ht).1.le
  rw [plan_edge x u ht]
  have bound : 0 ≤ 1 - (off x u t : ℝ) ∧ 1 - (off x u t : ℝ) ≤ 1 := by
    rcases h.off_binary hu ht with a|a <;> norm_num [a]
  exact ⟨le_min bound.1 pos, (min_le_left _ _).trans bound.2⟩

/-- An additive translation of every label leaves the setup identity
unchanged. Choosing the mark itself avoids a redundant constant. -/
theorem plan_labels (h : Box x π) {u : ℝ} (hu : 0 < u) :
    (plan x u).Increments x (mark x u) := by
  intro t ht
  rw [plan_stop h hu ht,off]
  omega

theorem first_fits (h : Box x π) (k : Fin m) :
    sigma m + stock x (x k) 0 ≤ 1 := by
  let i : Fin m := ⟨0,h.pos⟩
  have e : vertex x 0 = x i := vertex_left x i
  have ht : 0 < 4*m := by have := h.pos; omega
  have m1 := (M_bounds h (h.pos_x k) (h.lt_one k).le ht).2
  unfold stock
  by_cases ge : x k ≤ x i
  · rw [mark_one (show x k ≤ vertex x 0 by rw [e]; exact ge),e,Int.cast_one]
    linarith [h.upper i,h.pos_x k]
  · rw [mark,e,if_neg ge,Int.cast_zero]
    linarith [h.gap i k (lt_of_not_ge ge)]

theorem plan_feasible (h : Box x π) (k : Fin m) (r : ℕ) :
    (plan x (x k)).Feasible x r := by
  have hm := h.pos
  refine ⟨rfl,stock_terminal h (h.pos_x k),fun _ _ => le_rfl,
    fun _ lt => stock_nn x _ lt,?_,?_,fun _ lt => plan_cap h (h.pos_x k) lt⟩
  · intro t _
    simp only [plan,Schedule.padQ,add_zero,sub_zero]
    exact ⟨(sigma_pos hm).le.trans (pad_bounds hm).1.le,(pad_bounds hm).2.le⟩
  · simp only [plan,Schedule.firstQ,sub_zero]
    exact ⟨add_nonneg (sigma_pos hm).le (stock_nn x _ (by omega)),first_fits h k⟩

theorem plan_small (h : Box x π) (k : Fin m) (r : ℕ) :
    (plan x (x k)).Small m r :=
  ⟨fun _ _ => zero_lt_one, fun _ lt => stock_lt h (h.pos_x k) (h.lt_one k).le lt⟩


/-! Determine exactly which marks occur and where the suffix maxima switch. -/

theorem marked_left (h : Box x π) (i j : Fin m) :
    mark x (x (π j)) (leftIndex (π i)) = if j ≤ i then 1 else 0 := by
  have order : x (π j) ≤ x (π i) ↔ j ≤ i := h.rank.le_iff_le
  simp only [mark,vertex_left,order]

theorem right_cut (h : Box x π) (j : Fin m) (l : Fin (m+1)) :
    x (π j) ≤ y l ↔ j.succ ≤ l := by
  cases l using Fin.cases with
  | zero =>
    rw [y_zero]
    exact iff_of_false (not_le.mpr (h.pos_x _)) (by change ¬j.val+1 ≤ 0; omega)
  | succ i =>
    rcases lt_or_ge i j with lt|le
    · have a : y i.succ < x (π j) := by linarith [h.apart lt,sigma_pos h.pos]
      exact iff_of_false (not_le.mpr a) (by simpa using (not_le.mpr lt))
    · have a : x (π j) ≤ x (π i) := h.rank.monotone le
      exact iff_of_true (a.trans (h.target i)) (by simpa using le)

theorem marked_right (h : Box x π) (j : Fin m) (l : Fin (m+1)) :
    mark x (x (π j)) (rightIndex l) = if j.succ ≤ l then 1 else 0 := by
  simp only [mark,vertex_right h.pos,right_cut h]

/-- Beyond the chosen left time, every marked vertex has offset at least
the corresponding right coordinate, even if the other left vertices are
in a different permutation order. -/
theorem later (h : Box x π) (j : Fin m) (lt : leftIndex (π j) < t)
    (tn : t < 4*m) (high : x (π j) ≤ vertex x t) : y j.succ ≤ vertex x t := by
  have even : t%2 = 0 := by
    by_contra odd
    rw [vertex_odd x (by omega)] at high
    exact (not_le.mpr (h.pos_x _)) high
  rcases even_vertex tn even with ⟨i,rfl⟩ | ⟨l,rfl⟩
  · obtain ⟨a,rfl⟩ := π.surjective i
    rw [vertex_left] at high ⊢
    have le : j ≤ a := h.rank.le_iff_le.mp high
    have ne : j ≠ a := by intro eq; subst a; exact lt_irrefl _ lt
    linarith [h.apart (lt_of_le_of_ne le ne),sigma_pos h.pos]
  · rw [vertex_right h.pos] at high ⊢
    exact (actual_spacing h.pos).mono.monotone ((right_cut h j _).mp high)

theorem M_before (h : Box x π) (k : Fin m) (le : t ≤ leftIndex k) :
    M x (x k) t = 1 - x k := by
  have kn : leftIndex k < 4*m := by unfold leftIndex; omega
  have upper := (M_bounds h (h.pos_x k) (h.lt_one k).le (le.trans_lt kn)).2
  have lower := le_suffix (adjusted x (x k)) le kn
  have e : adjusted x (x k) (leftIndex k) = 1-x k := by
    simp [adjusted,mark]
  rw [e] at lower
  exact le_antisymm upper lower

theorem M_after (h : Box x π) (j : Fin m) (lt : leftIndex (π j) < t)
    (le : t ≤ rightIndex j.succ) :
    M x (x (π j)) t = 1 - y j.succ := by
  have rn := right_before h.pos j.succ
  have lower := le_suffix (adjusted x (x (π j))) le rn
  have e : adjusted x (x (π j)) (rightIndex j.succ) = 1-y j.succ := by
    simp [adjusted,marked_right h,vertex_right h.pos]
  rw [e] at lower
  apply le_antisymm _ lower
  apply suffix_le (le.trans_lt rn)
  intro l tl ln
  unfold adjusted mark
  split
  · rename_i high
    rw [Int.cast_one]
    linarith [later h j (lt.trans_le tl) ln high]
  · rw [Int.cast_zero]
    linarith [(h.vertex_bounds ln).1,y_upper h.pos j.succ]

theorem left_stock (h : Box x π) (j i : Fin m) :
    stock x (x (π j)) (leftIndex i) - x i =
      1 - y j.succ + (y j.succ - x (π j)) * (if i ≤ π j then 1 else 0) -
        (mark x (x (π j)) (leftIndex i) : ℝ) := by
  unfold stock
  rw [vertex_left]
  by_cases before : i ≤ π j
  · rw [if_pos before,M_before h (π j) (by unfold leftIndex; omega)]
    ring
  · have lr : leftIndex i ≤ rightIndex j.succ := by
      apply le_trans _ (right_after h.pos j.succ)
      unfold leftIndex
      omega
    rw [if_neg before,M_after h j (by unfold leftIndex; omega) lr]
    ring


private theorem count_lt (hk : k ≤ m) :
    (∑ i : Fin m, if i.val < k then (1 : ℝ) else 0) = (k : ℝ) := by
  have eq : (range m).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  calc
    _ = ∑ i ∈ range m, if i < k then (1 : ℝ) else 0 :=
      Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0) m
    _ = _ := by rw [sum_boole,eq,card_range]

theorem earlier_count (k : Fin m) :
    (∑ i, if i ≤ k then (1 : ℝ) else 0) = (k.val : ℝ)+1 := by
  have h : k.val+1 ≤ m := k.isLt
  calc
    _ = ∑ i : Fin m, if i.val < k.val+1 then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro i _
      simp only [show i ≤ k ↔ i.val < k.val+1 by omega]
    _ = _ := by rw [count_lt h]; push_cast; rfl

theorem marked_count (h : Box x π) (j : Fin m) :
    (∑ i : Fin m, (mark x (x (π j)) (leftIndex i) : ℝ)) = (m : ℝ)-j.val := by
  rw [← Equiv.sum_comp π (fun i => (mark x (x (π j)) (leftIndex i) : ℝ))]
  have eq : (∑ i : Fin m, (mark x (x (π j)) (leftIndex (π i)) : ℝ)) +
      (∑ i : Fin m, if i.val < j.val then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, (1 : ℝ) := by
        apply sum_congr rfl
        intro i _
        rw [marked_left h]
        rcases lt_or_ge i j with lt|ge
        · rw [if_neg (not_le.mpr lt),if_pos (show i.val < j.val from lt)]
          norm_num
        · rw [if_pos ge,if_neg (show ¬i.val < j.val by omega)]
          norm_num
      _ = _ := by simp
  rw [count_lt j.isLt.le] at eq
  linarith

theorem marked_weight (h : Box x π) (j : Fin m) :
    (∑ l : Fin (m+1), weight l * (mark x (x (π j)) (rightIndex l) : ℝ)) =
      (m : ℝ)*(1+epsilon m)*(1-y j.succ) - epsilon m*((m : ℝ)-(j.val+1 : ℝ)) := by
  calc
    _ = ∑ l, if j.succ ≤ l then weight l else 0 := by
      apply sum_congr rfl
      intro l _
      rw [marked_right h]
      split <;> norm_num
    _ = _ := by
      have h1 := (actual_spacing h.pos).tail j.succ
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one] at h1
      exact h1

theorem holding_delta (h : Box x π) (j : Fin m) :
    (∑ i : Fin m, (stock x (x (π j)) (leftIndex i) - x i)) =
      (m : ℝ)*(1-y j.succ) + (y j.succ-x (π j))*((π j).val+1 : ℝ) -
        ((m : ℝ)-j.val) := by
  simp_rw [left_stock h j]
  rw [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,earlier_count,marked_count h]


/-- The index factor is the number of earlier left vertices, including the
chosen one. It is one plus the zero-based time π j. -/
def score (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (j : Fin m) : ℝ :=
  ((π j).val+1 : ℝ) * ((1+epsilon m) * (y j.succ - x (π j))) - epsilon m

/-- Every linear alternative is attained by its own low-stock schedule. -/
theorem plan_cost (h : Box x π) (hr : r ≤ 3) (j : Fin m) :
    (plan x (x (π j))).cost x r - (Schedule.base x).cost x r = score x π j := by
  have a := plan_feasible h (π j) r
  have hz := plan_labels h (h.pos_x (π j))
  have total : (∑ l : Fin (m+1), weight l) = (m : ℝ) :=
    (actual_spacing h.pos).weights.total
  rw [a.cost_diff h hr _ hz, Path.difference, Path.summation_by_parts _ total]
  change (∑ i : Fin m, (mark x (x (π j)) (leftIndex i) : ℝ)) -
      (∑ l : Fin (m+1), weight l * (mark x (x (π j)) (rightIndex l) : ℝ)) +
      (∑ i : Fin m, (1+epsilon m) * (stock x (x (π j)) (leftIndex i) - x i)) = _
  rw [marked_count h, marked_weight h, ← Finset.mul_sum, holding_delta h, score]
  ring

def choices (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : Finset ℝ :=
  insert 0 (univ.image (score x π))

theorem zero_mem (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : 0 ∈ choices x π :=
  mem_insert_self _ _

def best (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : ℝ :=
  (choices x π).min' ⟨0,zero_mem x π⟩

theorem best_zero (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : best x π ≤ 0 :=
  min'_le _ _ (zero_mem x π)

theorem best_score (x : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (i : Fin m) :
    best x π ≤ score x π i := by
  have mem : score x π i ∈ choices x π :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  exact min'_le _ _ mem

theorem alternatives (h : Box x π) (hr : r ≤ 3) {g : ℝ} (mem : g ∈ choices x π) :
    ∃ p : Schedule, p.Feasible x r ∧ p.Small m r ∧
      p.cost x r = (Schedule.base x).cost x r + g := by
  rcases mem_insert.mp mem with zero|inImage
  · refine ⟨Schedule.base x,Schedule.base_feasible h r,Schedule.base_small h r,?_⟩
    rw [zero,add_zero]
  · obtain ⟨j,_,rfl⟩ := mem_image.mp inImage
    exact ⟨plan x (x (π j)),plan_feasible h (π j) r,plan_small h (π j) r,
      by linarith [plan_cost h hr j]⟩

/-- Lower bound on actual costs for all physical schedules, with unrestricted
stock and arbitrary partial production. -/
theorem cost_lower (h : Box x π) (hr : r ≤ 3) {p : Schedule} (a : p.Feasible x r) :
    (Schedule.base x).cost x r + best x π ≤ p.cost x r := by
  have labels := Schedule.valid_prefix p x
  have low := tight_box_cost h.pos π h.lo h.hi (a.asPath h.pos _ labels)
    (best_zero x π) (by
      intro i
      have h1 := best_score x π i
      rw [score,y_succ] at h1
      exact h1)
  have cost : best x π ≤ p.cost x r - (Schedule.base x).cost x r := by
    rw [a.cost_diff h hr _ labels]
    exact low
  linarith

/-- Exact unperturbed formula. The same selected schedule is feasible under
any stock limits at least one, and beats or ties all unrestricted schedules. -/
theorem exact_box (h : Box x π) (hr : r ≤ 3) :
    ∃ p : Schedule, p.Feasible x r ∧ p.Small m r ∧
      p.cost x r = (Schedule.base x).cost x r + best x π ∧
      ∀ q : Schedule, q.Feasible x r → p.cost x r ≤ q.cost x r := by
  have mem : best x π ∈ choices x π := min'_mem _ _
  obtain ⟨p,a,s,c⟩ := alternatives h hr mem
  exact ⟨p,a,s,c,fun _ b => c.trans_le (cost_lower h hr b)⟩


/-! Optional warehouse restrictions and the simultaneous positive tilt.
An admissibility predicate may rule out large stocks arbitrarily, provided
all schedules with stocks below one remain allowed. -/

def Allows (m r : ℕ) (A : Schedule → Prop) : Prop :=
  ∀ p, p.Small m r → A p

def limits (m r : ℕ) (H : ℕ → ℝ) (p : Schedule) : Prop :=
  (∀ t, t < r → p.pad (t+1) ≤ H t) ∧ (∀ t, t < 4*m → p.main t ≤ H (r+t))

theorem limits_allow {H : ℕ → ℝ} (hH : ∀ t, t < r+4*m → 1 ≤ H t) :
    Allows m r (limits m r H) := by
  intro p s
  constructor
  · intro t lt
    exact (s.1 (t+1) lt).le.trans (hH t (by omega))
  · intro t lt
    exact (s.2 t lt).le.trans (hH (r+t) (by omega))

theorem unlimited (m r : ℕ) : Allows m r (fun _ => True) := fun _ _ => trivial

def rho (m r : ℕ) : ℝ := epsilon m / (8*((r+4*m : ℕ) : ℝ))

theorem rho_positive (hm : 0 < m) (r : ℕ) : 0 < rho m r := by
  have hn : 0 < ((r+4*m : ℕ) : ℝ) := by exact_mod_cast (show 0 < r+4*m by omega)
  exact div_pos (actual_spacing hm).ep (by linarith)

theorem rho_total (hm : 0 < m) (r : ℕ) :
    rho m r * ((r+4*m : ℕ) : ℝ) = epsilon m/8 := by
  have hn : 0 < ((r+4*m : ℕ) : ℝ) := by exact_mod_cast (show 0 < r+4*m by omega)
  have eq := div_mul_cancel₀ (epsilon m)
    (show 8*((r+4*m : ℕ) : ℝ) ≠ 0 by linarith)
  unfold rho
  linarith

def Schedule.totalStock (p : Schedule) (m r : ℕ) : ℝ :=
  (∑ t ∈ range r, p.pad (t+1)) + ∑ t ∈ range (4*m), p.main t

def Schedule.priced (p : Schedule) (x : Fin m → ℝ) (r : ℕ) (a : ℝ) : ℝ :=
  p.cost x r + a * p.totalStock m r

theorem Schedule.totalStock_nn {p : Schedule} (a : p.Feasible x r) :
    0 ≤ p.totalStock m r :=
  add_nonneg (sum_nonneg fun t ht => a.padNN (t+1) (mem_range.mp ht))
    (sum_nonneg fun t ht => a.mainNN t (mem_range.mp ht))

theorem Schedule.totalStock_le {p : Schedule} (s : p.Small m r) :
    p.totalStock m r ≤ ((r+4*m : ℕ) : ℝ) := by
  have h1 : (∑ t ∈ range r, p.pad (t+1)) ≤ ∑ _ ∈ range r, (1 : ℝ) :=
    sum_le_sum fun t ht => (s.1 (t+1) (mem_range.mp ht)).le
  have h2 : (∑ t ∈ range (4*m), p.main t) ≤ ∑ _ ∈ range (4*m), (1 : ℝ) :=
    sum_le_sum fun t ht => (s.2 t (mem_range.mp ht)).le
  simpa [totalStock] using add_le_add h1 h2

def costs (x : Fin m → ℝ) (r : ℕ) (A : Schedule → Prop) (a : ℝ) : Set ℝ :=
  {w | ∃ p : Schedule, p.Feasible x r ∧ A p ∧ p.priced x r a = w}

def value (x : Fin m → ℝ) (r : ℕ) (A : Schedule → Prop) (a : ℝ) : ℝ :=
  sInf (costs x r A a)

variable {A : Schedule → Prop}

theorem least_zero (h : Box x π) (hr : r ≤ 3) (allow : Allows m r A) :
    IsLeast (costs x r A 0) ((Schedule.base x).cost x r + best x π) := by
  obtain ⟨p,a,s,eq,_⟩ := exact_box h hr
  constructor
  · exact ⟨p,a,allow p s,by simpa [Schedule.priced] using eq⟩
  · rintro _ ⟨q,b,_,rfl⟩
    simpa [Schedule.priced] using cost_lower h hr b

/-- Unperturbed V₀ equals B plus the minimum of zero and the m linear scores.
The infimum is attained by the schedule from exact_box. -/
theorem box_value (h : Box x π) (hr : r ≤ 3) (allow : Allows m r A) :
    value x r A 0 = (Schedule.base x).cost x r + best x π :=
  (least_zero h hr allow).csInf_eq

/-- All holdings gain the same strictly positive rho, including padding. -/
theorem perturbation (h : Box x π) (hr : r ≤ 3) (allow : Allows m r A) :
    value x r A 0 ≤ value x r A (rho m r) ∧
    value x r A (rho m r) ≤ value x r A 0 + epsilon m/8 := by
  obtain ⟨p,a,s,eq,_⟩ := exact_box h hr
  have mem : p.priced x r (rho m r) ∈ costs x r A (rho m r) := ⟨p,a,allow p s,rfl⟩
  have pos := rho_positive h.pos r
  have low : ∀ v ∈ costs x r A (rho m r),
      (Schedule.base x).cost x r + best x π ≤ v := by
    rintro _ ⟨q,b,_,rfl⟩
    exact (cost_lower h hr b).trans (le_add_of_nonneg_right
      (mul_nonneg pos.le (Schedule.totalStock_nn b)))
  rw [box_value h hr allow]
  constructor
  · exact le_csInf ⟨_,mem⟩ low
  · apply le_trans (csInf_le ⟨_,low⟩ mem)
    unfold Schedule.priced
    rw [eq,← rho_total h.pos r]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Schedule.totalStock_le s) pos.le) _


/-! The decision test is defined without reading any permutation.
The frame also contains points outside all the permutation boxes. -/

def Frame (x : Fin m → ℝ) : Prop :=
  ∀ i, 3*sigma m ≤ x i ∧ x i ≤ 4*(m : ℝ)*sigma m + epsilon m

theorem Box.frame (h : Box x π) : Frame x := by
  intro i
  obtain ⟨j,rfl⟩ := π.surjective i
  have le : (j.val : ℝ) + 1 ≤ m := by exact_mod_cast (show j.val+1 ≤ m from j.isLt)
  exact ⟨h.lower _, by linarith [h.hi j,
    mul_le_mul_of_nonneg_right le (sigma_pos h.pos).le]⟩

theorem Frame.bound (frame : Frame x) (hm : 0 < m) (i : Fin m) :
    0 < x i ∧ x i + sigma m ≤ 1 := by
  obtain ⟨lo,hi⟩ := frame i
  constructor <;> linarith [sigma_pos hm,(actual_spacing hm).unit,epsilon_small hm]

theorem Frame.even (frame : Frame x) (hm : 0 < m) (lt : t < 4*m) (e : t%2 = 0) :
    0 < vertex x t ∧ vertex x t < 1 := by
  rcases even_vertex lt e with ⟨i,rfl⟩ | ⟨j,rfl⟩
  · rw [vertex_left]
    exact ⟨(frame.bound hm i).1,by linarith [(frame.bound hm i).2,sigma_pos hm]⟩
  · rw [vertex_right hm]
    exact ⟨y_pos hm j,y_upper hm _⟩

theorem Frame.vertex_bounds (frame : Frame x) (hm : 0 < m) (lt : t < 4*m) :
    0 ≤ vertex x t ∧ vertex x t < 1 := by
  by_cases e : t%2 = 0
  · exact ⟨(frame.even hm lt e).1.le,(frame.even hm lt e).2⟩
  · rw [vertex_odd x (by omega)]
    norm_num

theorem Frame.edge (frame : Frame x) (hm : 0 < m) (lt : t+1 < 4*m) :
    0 < demand x t ∧ demand x t < 1 ∧ 0 < edgeFee m t := by
  have feePos : 0 < edgeFee m t :=
    (actual_spacing hm).positive_setup (t+1) (by omega) lt
  unfold demand closed
  by_cases e : t%2 = 0
  · have a := frame.even hm (t:=t) (by omega) e
    rw [if_pos a.1,vertex_odd x (t:=t+1) (by omega)]
    norm_num
    exact ⟨a.1,a.2,feePos⟩
  · have a := frame.even hm (t:=t+1) lt (by omega)
    rw [vertex_odd x (t:=t) (by omega)]
    norm_num
    exact ⟨by linarith [a.2],by linarith [a.1],feePos⟩

theorem Frame.baseline (frame : Frame x) (hm : 0 < m) (r : ℕ) :
    (Schedule.base x).Feasible x r ∧ (Schedule.base x).Small m r := by
  let first : Fin m := ⟨0,hm⟩
  have hu : vertex x 0 = x first := vertex_left x first
  refine ⟨⟨rfl,vertex_end hm x,fun _ _ => le_rfl,
    fun _ lt => (frame.vertex_bounds hm lt).1,?_,?_,?_⟩,
    fun _ _ => zero_lt_one,fun _ lt => (frame.vertex_bounds hm lt).2⟩
  · intro t _
    simp only [Schedule.base,Schedule.padQ,add_zero,sub_zero]
    exact ⟨(sigma_pos hm).le.trans (pad_bounds hm).1.le,(pad_bounds hm).2.le⟩
  · simp only [Schedule.firstQ,Schedule.base,hu,sub_zero]
    constructor <;> linarith [(frame.bound hm first).1,(frame.bound hm first).2,sigma_pos hm]
  · intro t _
    rw [Schedule.base_edge]
    unfold closed
    split <;> norm_num

def center (i : Fin m) : ℝ := 4*((i.val : ℝ)+1)*sigma m
def point (π : Equiv.Perm (Fin m)) (i : Fin m) : ℝ := center (π.symm i)
def inside (π : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {x | ∀ i, center i - sigma m < x (π i) ∧ x (π i) < center i + epsilon m}
def boxSet (π : Equiv.Perm (Fin m)) : Set (Fin m → ℝ) :=
  {x | ∀ i, center i - sigma m ≤ x (π i) ∧ x (π i) ≤ center i + epsilon m}

def accepted (m r : ℕ) (A : Schedule → Prop) : Set (Fin m → ℝ) :=
  {x | Frame x ∧ |(∑ i, x i) - (m : ℝ)/2| < sigma m/4 ∧
    (Schedule.base x).cost x r - epsilon m/2 < value x r A (rho m r)}

@[simp] theorem point_eq (π : Equiv.Perm (Fin m)) (i : Fin m) :
    point π (π i) = center i := by simp [point]

private theorem tri (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ)+1)) = (n : ℝ)*((n : ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem sum_centers (hm : 0 < m) : (∑ i : Fin m, center i) = (m : ℝ) / 2 := by
  have eq : (∑ i : Fin m, ((i.val : ℝ)+1)) = (m : ℝ)*((m : ℝ)+1)/2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)+1) m]
    exact tri m
  unfold center
  rw [← Finset.sum_mul, ← Finset.mul_sum,eq]
  linarith [congrArg (fun z => (m : ℝ)*z) (actual_spacing hm).unit]

theorem inside_point (hm : 0 < m) (π : Equiv.Perm (Fin m)) :
    point π ∈ inside π := by
  intro i
  rw [point_eq]
  constructor <;> linarith [sigma_pos hm,(actual_spacing hm).ep]

theorem inside_subset (π : Equiv.Perm (Fin m)) : inside π ⊆ boxSet π := by
  intro x hx i
  exact ⟨(hx i).1.le,(hx i).2.le⟩

theorem box_of_mem (hm : 0 < m) (hx : x ∈ boxSet π) : Box x π :=
  ⟨hm,fun i => (hx i).1,fun i => (hx i).2⟩


theorem best_center (hm : 0 < m) (π : Equiv.Perm (Fin m)) :
    best (point π) π = 0 := by
  have h := box_of_mem hm (inside_subset π (inside_point hm π))
  obtain ⟨p,a,_,eq,_⟩ := exact_box h (show 0 ≤ 3 by omega)
  have hz := Schedule.valid_prefix p (point π)
  have low : 0 ≤ p.cost (point π) 0 - (Schedule.base (point π)).cost (point π) 0 := by
    rw [a.cost_diff h (by omega) _ hz]
    exact center_cost hm π (point_eq π) (a.asPath hm _ hz)
  exact le_antisymm (best_zero _ _) (by linarith)

theorem point_accepted (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A)
    (π : Equiv.Perm (Fin m)) : point π ∈ accepted m r A := by
  have h := box_of_mem hm (inside_subset π (inside_point hm π))
  have low := (perturbation h hr allow).1
  rw [box_value h hr allow,best_center hm π] at low
  refine ⟨h.frame,?_,?_⟩
  · rw [← Equiv.sum_comp π (point π)]
    simp only [point_eq,sum_centers hm,sub_self,abs_zero]
    linarith [sigma_pos hm]
  · linarith [(actual_spacing hm).ep]

theorem upper_face (h : Box x π) (hr : r ≤ 3) (allow : Allows m r A)
    (j : Fin m) (top : x (π j) = center j + epsilon m) :
    value x r A (rho m r) ≤ (Schedule.base x).cost x r - 7*epsilon m/8 := by
  have gain := best_score x π j
  have eq : x (π j) = y j.succ := by rw [y_succ]; exact top
  rw [score,eq,sub_self,mul_zero,mul_zero] at gain
  have upper := (perturbation h hr allow).2
  rw [box_value h hr allow] at upper
  linarith

theorem lower_face (h : Box x π) (j : Fin m) (bot : x (π j) = center j - sigma m) :
    (∑ i, x i) ≤ (m : ℝ)/2 - sigma m/2 := by
  have half : (m : ℝ)*epsilon m = sigma m/2 := by
    have hp : (0 : ℝ) < m := by exact_mod_cast h.pos
    have eq : epsilon m * (2*(m : ℝ)) = sigma m :=
      div_mul_cancel₀ _ (by linarith)
    linarith
  have est (i : Fin m) : x (π i) ≤
      center i + epsilon m - (if i = j then sigma m else 0) := by
    by_cases eq : i = j
    · subst i
      rw [if_pos rfl,bot]
      linarith [(actual_spacing h.pos).ep]
    · rw [if_neg eq,sub_zero]
      exact h.hi i
  have upper := Finset.sum_le_sum (s:=univ) (fun i _ => est i)
  rw [Equiv.sum_comp π x,sum_sub_distrib,sum_add_distrib,sum_centers h.pos,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,half] at upper
  simp only [sum_ite_eq',mem_univ,if_true] at upper
  linarith

theorem no_boundary (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A)
    (hx : x ∈ accepted m r A) (closedBox : x ∈ boxSet π) :
    x ∈ inside π := by
  have h := box_of_mem hm closedBox
  intro j
  constructor
  · rcases lt_or_eq_of_le (closedBox j).1 with lt|eq
    · exact lt
    · have upper := lower_face h j eq.symm
      linarith [(abs_lt.mp hx.2.1).1,sigma_pos hm]
  · rcases lt_or_eq_of_le (closedBox j).2 with lt|eq
    · exact lt
    · linarith [upper_face h hr allow j eq,hx.2.2,(actual_spacing hm).ep]


/-! Count distinct connected components without assuming that whole box
interiors are accepted, or that the acceptance set itself is open. -/

theorem inside_open (π : Equiv.Perm (Fin m)) : IsOpen (inside π) := by
  have eq : inside π = ⋂ i, {x : Fin m → ℝ | center i - sigma m < x (π i)} ∩
                                    {x : Fin m → ℝ | x (π i) < center i + epsilon m} := by
    ext
    simp [inside]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_lt continuous_const (continuous_apply (π i))).inter
    (isOpen_lt (continuous_apply (π i)) continuous_const)

theorem box_closed (π : Equiv.Perm (Fin m)) : IsClosed (boxSet π) := by
  have eq : boxSet π = ⋂ i, {x : Fin m → ℝ | center i - sigma m ≤ x (π i)} ∩
                                    {x : Fin m → ℝ | x (π i) ≤ center i + epsilon m} := by
    ext
    simp [boxSet]
  rw [eq]
  apply isClosed_iInter
  intro i
  exact (isClosed_le continuous_const (continuous_apply (π i))).inter
    (isClosed_le (continuous_apply (π i)) continuous_const)

theorem unique_box (hm : 0 < m) {τ : Equiv.Perm (Fin m)}
    (a : x ∈ boxSet π) (b : x ∈ boxSet τ) : π = τ := by
  have ha := box_of_mem hm a
  have hb := box_of_mem hm b
  apply Equiv.ext
  intro i
  obtain ⟨j,eq⟩ := τ.surjective (π i)
  rcases lt_trichotomy i j with lt|same|gt
  · have hz := hb.apart lt
    rw [eq] at hz
    linarith [ha.target i,sigma_pos hm]
  · subst j
    exact eq.symm
  · have hz := hb.target j
    rw [eq] at hz
    linarith [ha.apart gt,sigma_pos hm]

theorem component_inside (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A)
    (π : Equiv.Perm (Fin m)) :
    connectedComponentIn (accepted m r A) (point π) ⊆ inside π := by
  have p := point_accepted hm hr allow π
  have dis : Disjoint (inside π) (boxSet π)ᶜ := by
    exact Set.disjoint_left.mpr (fun _ mx nx => nx (inside_subset π mx))
  have cover : connectedComponentIn (accepted m r A) (point π) ⊆
      inside π ∪ (boxSet π)ᶜ := by
    intro x hx
    by_cases mem : x ∈ boxSet π
    · exact Or.inl (no_boundary hm hr allow (connectedComponentIn_subset _ _ hx) mem)
    · exact Or.inr mem
  exact IsPreconnected.subset_left_of_subset_union
    (inside_open π) (box_closed π).isOpen_compl dis cover
    ⟨point π,mem_connectedComponentIn p,inside_point hm π⟩
    isPreconnected_connectedComponentIn

theorem components_injective (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A) :
    Function.Injective (fun π : Equiv.Perm (Fin m) =>
      connectedComponentIn (accepted m r A) (point π)) := by
  intro π τ eq
  dsimp only at eq
  have other : point τ ∈ connectedComponentIn (accepted m r A) (point π) := by
    rw [eq]
    exact mem_connectedComponentIn (point_accepted hm hr allow τ)
  exact unique_box hm (inside_subset π (component_inside hm hr allow π other))
    (inside_subset τ (inside_point hm τ))

/-- Explicit finite family of m! distinct components of the acceptance set.
No finiteness assumption is made on the full set of components. -/
theorem factorial_components (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A) :
    ∃ C : Set (Set (Fin m → ℝ)), C.Finite ∧ C.ncard = m.factorial ∧
      ∀ U ∈ C, ∃ x ∈ accepted m r A, U = connectedComponentIn (accepted m r A) x := by
  let f := fun π : Equiv.Perm (Fin m) => connectedComponentIn (accepted m r A) (point π)
  refine ⟨Set.range f, Set.finite_range _, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective (show Function.Injective f from
      components_injective hm hr allow), Nat.card_eq_fintype_card,
      Fintype.card_perm,Fintype.card_fin]
  · rintro _ ⟨π,rfl⟩
    exact ⟨point π,point_accepted hm hr allow π,rfl⟩


/-! Minimum attainment after the tilt.
Fix the finite vector of edge openings. The coordinatewise infimum over
that class preserves all linear difference inequalities between consecutive
stocks. It may close an additional edge, which cannot increase its setup.
This gives a finite set of representatives for minimization even with
unlimited storage. It need not be enumerated by the reduction. -/

def Below (m r : ℕ) (p q : Schedule) : Prop :=
  (∀ t, t ≤ r → p.pad t ≤ q.pad t) ∧ (∀ t, t < 4*m → p.main t ≤ q.main t)

def Downward (m r : ℕ) (A : Schedule → Prop) : Prop :=
  ∀ p q, Below m r p q → A q → A p

theorem downward_limits (m r : ℕ) (H : ℕ → ℝ) :
    Downward m r (limits m r H) := by
  intro p q le aq
  exact ⟨fun t h => (le.1 (t+1) h).trans (aq.1 t h),
    fun t h => (le.2 t h).trans (aq.2 t h)⟩

theorem downward_unlimited (m r : ℕ) : Downward m r (fun _ => True) :=
  fun _ _ _ _ => trivial

abbrev Mask (m : ℕ) := Fin (4*m-1) → Bool

def pattern (p : Schedule) (x : Fin m → ℝ) : Mask m :=
  fun t => decide (0 < p.edgeQ x t.val)

def family (x : Fin m → ℝ) (r : ℕ) (d : Mask m) : Set Schedule :=
  {p | p.Feasible x r ∧ pattern p x = d}

def coordInf (S : Set Schedule) (u : Schedule → ℝ) : ℝ := sInf (u '' S)

def envelope (x : Fin m → ℝ) (r : ℕ) (d : Mask m) : Schedule where
  pad t := coordInf (family x r d) (fun p => p.pad t)
  main t := coordInf (family x r d) (fun p => p.main t)

variable {S : Set Schedule} {u v : Schedule → ℝ} {p : Schedule} {d : Mask m}

private theorem coord_nn (hne : S.Nonempty) (hu : ∀ q ∈ S, 0 ≤ u q) :
    0 ≤ coordInf S u := by
  apply le_csInf (hne.image u)
  rintro _ ⟨q,hq,rfl⟩
  exact hu q hq

private theorem coord_le (hp : p ∈ S) (hu : ∀ q ∈ S, 0 ≤ u q) :
    coordInf S u ≤ u p := by
  apply csInf_le _ (Set.mem_image_of_mem u hp)
  refine ⟨0,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hu q hq

/-- A bound involving two stock coordinates passes to their separate infima. -/
private theorem coord_bound {c : ℝ} (hne : S.Nonempty) (hu : ∀ q ∈ S, 0 ≤ u q)
    (h : ∀ q ∈ S, u q ≤ v q + c) : coordInf S u ≤ coordInf S v + c := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (hne.image v)
  rintro _ ⟨q,hq,rfl⟩
  exact sub_le_iff_le_add.mpr ((coord_le hq hu).trans (h q hq))

private theorem coord_interval {D c : ℝ} (hne : S.Nonempty)
    (hu : ∀ q ∈ S, 0 ≤ u q) (hv : ∀ q ∈ S, 0 ≤ v q)
    (h : ∀ q ∈ S, 0 ≤ D + v q - u q ∧ D + v q - u q ≤ c) :
    0 ≤ D + coordInf S v - coordInf S u ∧ D + coordInf S v - coordInf S u ≤ c := by
  have h1 := coord_bound (c:=D) (v:=v) hne hu (by
    intro q hq
    linarith [(h q hq).1])
  have h2 := coord_bound (c:=c-D) (v:=u) hne hv (by
    intro q hq
    linarith [(h q hq).2])
  constructor <;> linarith

private theorem family_pad (t : ℕ) (ht : t ≤ r) :
    ∀ q ∈ family x r d, 0 ≤ q.pad t :=
  fun _ hq => hq.1.padNN t ht

private theorem family_main (t : ℕ) (ht : t < 4*m) :
    ∀ q ∈ family x r d, 0 ≤ q.main t :=
  fun _ hq => hq.1.mainNN t ht

theorem envelope_below (a : p.Feasible x r) :
    Below m r (envelope x r (pattern p x)) p := by
  have hp : p ∈ family x r (pattern p x) := ⟨a,rfl⟩
  exact ⟨fun t h => coord_le hp (family_pad t h),
    fun t h => coord_le hp (family_main t h)⟩

theorem envelope_feasible (hm : 0 < m) (a : p.Feasible x r) :
    (envelope x r (pattern p x)).Feasible x r := by
  have ne : (family x r (pattern p x)).Nonempty := ⟨p,a,rfl⟩
  have below := envelope_below a
  have pad (t : ℕ) (ht : t ≤ r) : 0 ≤ (envelope x r (pattern p x)).pad t :=
    coord_nn ne (family_pad t ht)
  have main (t : ℕ) (ht : t < 4*m) : 0 ≤ (envelope x r (pattern p x)).main t :=
    coord_nn ne (family_main t ht)
  refine ⟨le_antisymm ((below.1 0 (by omega)).trans_eq a.initial) (pad 0 (by omega)),
    le_antisymm ((below.2 (4*m-1) (by omega)).trans_eq a.terminal)
      (main (4*m-1) (by omega)),pad,main,?_,?_,?_⟩
  · intro t ht
    exact coord_interval (D:=padDemand m) ne (family_pad t ht.le) (family_pad (t+1) ht)
      (fun _ hp => hp.1.padCap t ht)
  · exact coord_interval (D:=sigma m) ne (family_pad r le_rfl) (family_main 0 (by omega))
      (fun _ hp => hp.1.firstCap)
  · intro t ht
    exact coord_interval (D:=demand x t) ne (family_main t (by omega))
      (family_main (t+1) ht) (fun _ hp => hp.1.edgeCap t ht)


theorem envelope_shut (a : p.Feasible x r) (ht : t+1 < 4*m)
    (shut : ¬ 0 < p.edgeQ x t) :
    ¬ 0 < (envelope x r (pattern p x)).edgeQ x t := by
  have ne : (family x r (pattern p x)).Nonempty := ⟨p,a,rfl⟩
  have cap (q : Schedule) (hq : q ∈ family x r (pattern p x)) :
      0 ≤ q.edgeQ x t ∧ q.edgeQ x t ≤ 0 := by
    refine ⟨(hq.1.edgeCap t ht).1,le_of_not_gt ?_⟩
    intro openQ
    have eq := congrFun hq.2 (⟨t,by omega⟩ : Fin (4*m-1))
    simp [pattern,shut,openQ] at eq
  exact not_lt.mpr (coord_interval (D:=demand x t) (c:=0) ne
    (family_main t (by omega)) (family_main (t+1) ht) cap).2

theorem envelope_setups (hm : 0 < m) (hr : r ≤ 3) (a : p.Feasible x r) :
    (envelope x r (pattern p x)).setups x r ≤ p.setups x r := by
  rw [(envelope_feasible hm a).setup_formula hm hr,a.setup_formula hm hr]
  apply add_le_add_right
  apply sum_le_sum
  intro t mem
  have ht : t+1 < 4*m := by have := mem_range.mp mem; omega
  unfold Schedule.charge
  by_cases h : 0 < p.edgeQ x t
  · rw [if_pos h]
    split
    · exact le_rfl
    · exact ((actual_spacing hm).positive_setup (t+1) (by omega) ht).le
  · rw [if_neg h,if_neg (envelope_shut a ht h)]

theorem envelope_priced (hm : 0 < m) (hr : r ≤ 3) (a : p.Feasible x r)
    {rate : ℝ} (ha : 0 ≤ rate) :
    (envelope x r (pattern p x)).priced x r rate ≤ p.priced x r rate := by
  have below := envelope_below a
  have tilt : 0 ≤ 1 + epsilon m := by linarith [(actual_spacing hm).ep]
  have hold : (envelope x r (pattern p x)).holding m ≤ p.holding m := by
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left
      (below.2 (leftIndex i) (by unfold leftIndex; omega)) tilt
  have stockLe : (envelope x r (pattern p x)).totalStock m r ≤ p.totalStock m r := by
    apply add_le_add
    · exact sum_le_sum fun t ht => below.1 (t+1) (mem_range.mp ht)
    · exact sum_le_sum fun t ht => below.2 t (mem_range.mp ht)
  have outputLe : (envelope x r (pattern p x)).output x r ≤ p.output x r := by
    rw [(envelope_feasible hm a).fixed_output,a.fixed_output]
  exact add_le_add (add_le_add (add_le_add outputLe (envelope_setups hm hr a)) hold)
    (mul_le_mul_of_nonneg_left stockLe ha)

/-- The infimum agrees with an attained optimum throughout the query frame.
Downward closure applies both to unlimited stock and arbitrary coordinatewise
stock caps. This existence argument uses no compactness or continuity of the
fixed setup charge, and makes no claim of fast enumeration. -/
theorem minimum_attained (hm : 0 < m) (hr : r ≤ 3) (frame : Frame x)
    (allow : Allows m r A) (down : Downward m r A) {rate : ℝ} (ha : 0 ≤ rate) :
    ∃ p : Schedule, p.Feasible x r ∧ A p ∧ p.priced x r rate = value x r A rate ∧
      ∀ q : Schedule, q.Feasible x r → A q → p.priced x r rate ≤ q.priced x r rate := by
  classical
  let good := fun d : Mask m => (envelope x r d).Feasible x r ∧ A (envelope x r d)
  let choices := (univ : Finset (Mask m)).filter good
  have mem (q : Schedule) (a : q.Feasible x r) (aq : A q) : pattern q x ∈ choices :=
    mem_filter.mpr ⟨mem_univ _,envelope_feasible hm a,down _ _ (envelope_below a) aq⟩
  have b := frame.baseline hm r
  have ne : choices.Nonempty := ⟨_,mem _ b.1 (allow _ b.2)⟩
  obtain ⟨d,hd,low⟩ := Finset.exists_min_image choices
    (fun d => (envelope x r d).priced x r rate) ne
  obtain ⟨feas,adm⟩ := (mem_filter.mp hd).2
  have win (q : Schedule) (a : q.Feasible x r) (aq : A q) :
      (envelope x r d).priced x r rate ≤ q.priced x r rate :=
    (low _ (mem q a aq)).trans (envelope_priced hm hr a ha)
  have least : IsLeast (costs x r A rate) ((envelope x r d).priced x r rate) := by
    refine ⟨⟨_,feas,adm,rfl⟩,?_⟩
    rintro _ ⟨q,a,aq,rfl⟩
    exact win q a aq
  exact ⟨_,feas,adm,least.csInf_eq.symm,win⟩


/-! The scalar test uses the oracle only on the frame. Its behavior elsewhere
is unrestricted. The bound on computation-tree height is external. -/

def ExactOnFrame (m r : ℕ) (A : Schedule → Prop) (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x, Frame x → IsLeast (costs x r A (rho m r)) (F x)

def test (m r : ℕ) (F : (Fin m → ℝ) → ℝ) : Set (Fin m → ℝ) :=
  {x | Frame x ∧ |(∑ i, x i) - (m : ℝ)/2| < sigma m/4 ∧
    (Schedule.base x).cost x r - epsilon m/2 < F x}

theorem exact_on_frame (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A)
    (down : Downward m r A) :
    ExactOnFrame m r A (fun x => value x r A (rho m r)) := by
  intro x frame
  obtain ⟨p,a,ap,hp,win⟩ := minimum_attained hm hr frame allow down (rho_positive hm r).le
  refine ⟨⟨p,a,ap,hp⟩,?_⟩
  rintro _ ⟨q,b,aq,rfl⟩
  exact hp.symm.trans_le (win q b aq)

theorem test_eq {F : (Fin m → ℝ) → ℝ} (exactF : ExactOnFrame m r A F) :
    test m r F = accepted m r A := by
  ext x
  constructor
  · rintro ⟨frame,close,strict⟩
    refine ⟨frame,close,?_⟩
    rw [value,(exactF x frame).csInf_eq]
    exact strict
  · rintro ⟨frame,close,strict⟩
    refine ⟨frame,close,?_⟩
    rw [value,(exactF x frame).csInf_eq] at strict
    exact strict

/-- Any exact scalar answer on the frame gives at least m! components.
A component is counted by exhibiting an accepted representative point.
This holds with unrestricted stocks and with any end-stock bounds ≥ 1. -/
theorem terminal_separation (hm : 0 < m) (hr : r ≤ 3) (allow : Allows m r A)
    {F : (Fin m → ℝ) → ℝ} (exactF : ExactOnFrame m r A F) :
    ∃ C : Set (Set (Fin m → ℝ)), C.Finite ∧ C.ncard = m.factorial ∧
      ∀ U ∈ C, ∃ x ∈ test m r F, U = connectedComponentIn (test m r F) x := by
  rw [test_eq exactF]
  exact factorial_components hm hr allow

end Charge.Unbounded.Witness

#print axioms Charge.Unbounded.Witness.Frame.edge
#print axioms Charge.Unbounded.Witness.reverse_stock
#print axioms Charge.Unbounded.Witness.plan_feasible
#print axioms Charge.Unbounded.Witness.plan_cost
#print axioms Charge.Unbounded.Witness.cost_lower
#print axioms Charge.Unbounded.Witness.exact_box
#print axioms Charge.Unbounded.Witness.box_value
#print axioms Charge.Unbounded.Witness.perturbation
#print axioms Charge.Unbounded.Witness.minimum_attained
#print axioms Charge.Unbounded.Witness.exact_on_frame
#print axioms Charge.Unbounded.Witness.factorial_components
#print axioms Charge.Unbounded.Witness.terminal_separation

