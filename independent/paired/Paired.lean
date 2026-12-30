import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
open Finset
namespace Charge.Paired

/-! Paired narrow-warehouse reduction. Each block has 4d periods.
    Fin d is zero-based. A permutation sends a coordinate to its rank.
    Every group uses both its original and its reflected block.

Main statements
* Data.segment_iff, Data.recurrence_iff and Data.exact_of_reach
* Data.rank_bound, Data.face_witness and Data.outside_gap
* Data.accepted_iff, Data.component_eq and Data.exact_count
* Data.serial_equiv, Data.true_minimum and Data.oracle_count
* chosen_count, dim_scale and count_growth

Only the finite reduction and component count are formalized here. -/

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Rank (d : ℕ) := Equiv.Perm (Fin d)
abbrev Product (B d : ℕ) := Fin B → Point d
abbrev Orders (B d : ℕ) := Fin B → Rank d
abbrev Key (B : ℕ) := Fin B × Bool
abbrev Stock := ℕ → ℝ

structure Data (d : ℕ) where
  q : ℝ
  H : ℝ
  σ : ℝ
  hd : 0 < d
  hs : 0 < σ
  gap : H < q
  small : q-H ≤ σ
  width : (4*(d:ℝ)+3)*σ < H

variable {d B r t : ℕ} {x : Point d} {π : Rank d}

def L (i : Fin d) : ℕ := 2*i.val
def R (j : Fin d) : ℕ := 2*d+2+2*j.val

theorem LR (i j : Fin d) : L i < R j ∧ R j ≤ 4*d := by
  unfold L R
  omega

def base (t : ℕ) : ℤ := if t%2 = 0 then 1 else 0
def shut (u : ℝ) : ℤ := if u = 0 then 1 else 0

theorem shut_mem (u : ℝ) : shut u = 0 ∨ shut u = 1 := by
  unfold shut
  split <;> simp

def weight (d t : ℕ) : ℝ :=
  ∑ i : Fin d, if L i ≤ t ∧ t < R i then (1:ℝ) else 0

theorem weight_pos (hd : 0 < d) (ht : t < 4*d) : 0 < weight d t := by
  unfold weight
  refine sum_pos' (fun i _ => by split <;> norm_num) ?_
  by_cases small : t < 2*d+2
  · exact ⟨⟨0,hd⟩,mem_univ _,by rw [if_pos (by unfold L R; dsimp; omega)]; norm_num⟩
  · exact ⟨⟨d-1,by omega⟩,mem_univ _,by rw [if_pos (by unfold L R; dsimp; omega)]; norm_num⟩

def savings (d : ℕ) (e : ℕ → ℤ) : ℝ :=
  ∑ t ∈ range (4*d), weight d t * (e t:ℝ)

/-- The weighted closures equal the sum of interval counts. -/
theorem charge_sum (d : ℕ) (e : ℕ → ℤ) :
    savings d e = ∑ i : Fin d, ∑ t ∈ Ico (L i) (R i), (e t:ℝ) := by
  unfold savings weight
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have eq : (range (4*d)).filter (fun t => L i ≤ t ∧ t < R i) = Ico (L i) (R i) := by
    ext z
    simp only [mem_filter,mem_range,mem_Ico]
    have := (LR i i).2
    omega
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← sum_filter,eq]

def before (t : ℕ) : ℝ := (((t+1)/2 : ℕ):ℝ)
def benchmark (d : ℕ) : ℝ := (d:ℝ)*(d+1)

theorem baseline_score (d : ℕ) : savings d base = benchmark d := by
  have step (i : ℕ) : (base i:ℝ) = before (i+1) - before i := by
    unfold before base
    split
    · rw [show (i+1+1)/2 = (i+1)/2+1 by omega]
      push_cast
      ring
    · rw [show (i+1+1)/2 = (i+1)/2 by omega]
      simp
  rw [charge_sum]
  have each (i : Fin d) : ∑ t ∈ Ico (L i) (R i), (base t:ℝ) = (d:ℝ)+1 := by
    simp_rw [step]
    rw [sum_Ico_sub before (LR i i).1.le]
    unfold before L R
    rw [show (2*d+2+2*i.val+1)/2 = d+1+i.val by omega,
        show (2*i.val+1)/2 = i.val by omega]
    push_cast
    ring
  simp_rw [each]
  simp [benchmark]
  ring

/-- Integer closure deviations telescope against any matching of the endpoints. -/
theorem gains {e z : ℕ → ℤ} (π : Rank d)
    (step : ∀ t, t < 4*d → z (t+1)-z t = e t-base t) :
    savings d e = benchmark d +
      ∑ i : Fin d, ((z (R (π i)):ℝ) - z (L i)) := by
  have e1 : savings d e - savings d base =
      ∑ i : Fin d, ((z (R i):ℝ) - z (L i)) := by
    rw [charge_sum,charge_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib, ← sum_Ico_sub (fun t => (z t:ℝ)) (LR i i).1.le]
    refine sum_congr rfl fun t ht => ?_
    have h := (mem_Ico.mp ht).2.trans_le (LR i i).2
    have : ((z (t+1)-z t:ℤ):ℝ) = ((e t-base t:ℤ):ℝ) := by rw [step t h]
    simpa using this.symm
  rw [baseline_score,sum_sub_distrib] at e1
  rw [sum_sub_distrib, Equiv.sum_comp π (fun i => (z (R i):ℝ))]
  linarith

/-! Computing the edge weights without summing over all intervals. -/

private theorem crossing (i j : Fin d) (t : ℕ) :
    (if L i ≤ t ∧ t < R j then (1:ℝ) else 0) =
      (if L i ≤ t then (1:ℝ) else 0) - (if R j ≤ t then (1:ℝ) else 0) := by
  have := (LR i j).1
  split <;> split <;> split <;> norm_num <;> omega

theorem weight_endpoints (π : Rank d) (t : ℕ) :
    (∑ i, if L i ≤ t ∧ t < R (π i) then (1:ℝ) else 0) =
      (∑ i : Fin d, if L i ≤ t then (1:ℝ) else 0) -
      (∑ i : Fin d, if R i ≤ t then (1:ℝ) else 0) := by
  simp_rw [crossing]
  rw [sum_sub_distrib, Equiv.sum_comp π (fun i => if R i ≤ t then (1:ℝ) else 0)]

theorem weight_matching (π : Rank d) (t : ℕ) :
    (∑ i, if L i ≤ t ∧ t < R (π i) then (1:ℝ) else 0) = weight d t := by
  rw [weight_endpoints]
  exact (weight_endpoints (Equiv.refl _) t).symm

private theorem initial_count (d m : ℕ) :
    (∑ i : Fin d, if i.val < m then (1:ℝ) else 0) = (min d m:ℕ) := by
  have eq : (range d).filter (fun i => i < m) = range (min d m) := by
    ext i
    simp
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then (1:ℝ) else 0) d,← sum_filter,eq]
  simp

/-- The second subtraction inside min is truncated subtraction on naturals.
All indices in this expression depend only on the public period number. -/
theorem weight_formula (d t : ℕ) :
    weight d t = (min d (t/2+1):ℕ) - ((min d (t/2-d):ℕ):ℝ) := by
  rw [← weight_matching (Equiv.refl _),weight_endpoints,← initial_count,← initial_count]
  have left (i : Fin d) : (L i ≤ t) = (i.val < t/2+1) := by unfold L; exact propext (by omega)
  have right (i : Fin d) : (R i ≤ t) = (i.val < t/2-d) := by unfold R; exact propext (by omega)
  simp_rw [left,right]

namespace Data

variable (p : Data d)

def center (i : Fin d) := 4*((i.val:ℝ)+1)*p.σ
def low (i : Fin d) := p.center i - p.σ
def anchor := (4*(d:ℝ)+2)*p.σ
def reflect (x : Point d) : Point d := fun i => 4*((d:ℝ)+1)*p.σ-x i
def rev (π : Rank d) : Rank d := π.trans Fin.revPerm
def Frame (x : Point d) : Prop := ∀ i, 2*p.σ ≤ x i ∧ x i ≤ p.anchor
def Box (π : Rank d) (x : Point d) : Prop :=
  ∀ i, p.low (π i) ≤ x i ∧ x i ≤ p.center (π i)+p.σ

theorem hpos : 0 < p.H := by
  linarith [p.width,p.hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) p.hs.le]

theorem qpos : 0 < p.q := p.hpos.trans p.gap

theorem center_bounds (i : Fin d) :
    4*p.σ ≤ p.center i ∧ p.center i ≤ 4*(d:ℝ)*p.σ := by
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) p.hs.le
  have b := mul_le_mul_of_nonneg_right
    (show (i.val:ℝ)+1 ≤ d by exact_mod_cast i.isLt) p.hs.le
  unfold center
  constructor <;> linarith

theorem apart {i j : Fin d} (lt : i < j) : p.center i+4*p.σ ≤ p.center j := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from lt)
  unfold center
  linarith [mul_le_mul_of_nonneg_right h p.hs.le]

theorem reversed (i : Fin d) :
    p.center (Fin.revPerm i) = 4*((d:ℝ)+1)*p.σ-p.center i := by
  rw [Fin.revPerm_apply,center,Fin.val_rev,Nat.cast_sub i.isLt,center]
  push_cast
  ring

theorem frame_of_box (b : p.Box π x) : p.Frame x := by
  intro i
  obtain ⟨a,c⟩ := b i
  unfold low at a
  unfold anchor
  constructor <;> linarith [p.center_bounds (π i),p.hs]

theorem frame_reflect (h : p.Frame x) : p.Frame (p.reflect x) := by
  intro i
  obtain ⟨a,b⟩ := h i
  unfold anchor at b
  unfold reflect anchor
  constructor <;> linarith

theorem box_reflect (b : p.Box π x) : p.Box (rev π) (p.reflect x) := by
  intro i
  obtain ⟨a,c⟩ := b i
  unfold low at a
  simp only [low,rev,Equiv.trans_apply,p.reversed,reflect]
  constructor <;> linarith

theorem reflect_face (i : Fin d) (h : x i = p.center (π i) + p.σ) :
    p.reflect x i = p.low (rev π i) := by
  simp only [low,rev,Equiv.trans_apply,p.reversed,reflect]
  linarith

def vertex (x : Point d) (t : ℕ) : ℝ :=
  if t%2 = 1 then 0 else
  if a : t/2 < d then x ⟨t/2,a⟩ else
  if t/2 = d then p.anchor else
  if b : t/2-d-1 < d then p.q-p.H+p.low ⟨t/2-d-1,b⟩ else 0

@[simp] theorem vL (x : Point d) (i : Fin d) : p.vertex x (L i) = x i := by
  unfold vertex L
  rw [if_neg (by omega),dif_pos (by omega)]
  congr 1
  ext
  simp

@[simp] theorem vR (x : Point d) (i : Fin d) :
    p.vertex x (R i) = p.q-p.H+p.low i := by
  unfold vertex R
  rw [if_neg (by omega),dif_neg (by omega),if_neg (by omega),dif_pos (by omega)]
  congr 2
  ext
  simp only
  omega

theorem vA (x : Point d) : p.vertex x (2*d) = p.anchor := by
  unfold vertex
  rw [if_neg (by omega),dif_neg (by omega),if_pos (by omega)]

theorem vOdd (x : Point d) (odd : t%2 = 1) : p.vertex x t = 0 := by
  rw [vertex,if_pos odd]

theorem classify (ht : t ≤ 4*d) (even : t%2 = 0) :
    (∃ i : Fin d, t = L i) ∨ t = 2*d ∨ ∃ j : Fin d, t = R j := by
  by_cases lt : t < 2*d
  · exact Or.inl ⟨⟨t/2,by omega⟩, by unfold L; dsimp; omega⟩
  by_cases same : t = 2*d
  · exact Or.inr (Or.inl same)
  exact Or.inr (Or.inr ⟨⟨t/2-d-1,by omega⟩, by unfold R; dsimp; omega⟩)

theorem even_bounds (f : p.Frame x) (ht : t ≤ 4*d) (even : t%2 = 0) :
    0 < p.vertex x t ∧ p.vertex x t < p.H := by
  rcases classify ht even with ⟨i,rfl⟩|rfl|⟨i,rfl⟩
  · rw [p.vL]
    obtain ⟨a,b⟩ := f i
    unfold anchor at b
    constructor <;> linarith [p.width,p.hs]
  · rw [p.vA]
    unfold anchor
    constructor <;> linarith [p.width,p.hs,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) p.hs.le]
  · rw [p.vR,low]
    constructor <;> linarith [p.center_bounds i,p.hs,p.gap,p.small,p.width]

theorem v_bounds (f : p.Frame x) (ht : t ≤ 4*d) :
    0 ≤ p.vertex x t ∧ p.vertex x t < p.H := by
  by_cases h : t%2 = 0
  · have e := p.even_bounds f ht h
    exact ⟨e.1.le,e.2⟩
  rw [p.vOdd x (by omega : t%2 = 1)]
  exact ⟨le_rfl,p.hpos⟩

def demand (x : Point d) (t : ℕ) :=
  p.q*(1-(base t:ℝ)) + p.vertex x t - p.vertex x (t+1)

theorem demand_bounds (f : p.Frame x) (ht : t < 4*d) :
    0 < p.demand x t ∧ p.demand x t < p.q := by
  unfold demand base
  by_cases h : t%2 = 0
  · rw [if_pos h,p.vOdd x (by omega : (t+1)%2=1)]
    push_cast
    constructor <;> linarith [p.even_bounds f ht.le h,p.gap]
  · rw [if_neg h,p.vOdd x (by omega : t%2=1)]
    push_cast
    constructor <;> linarith [p.even_bounds f ht (by omega : (t+1)%2=0),p.gap]

/-! The segment test and reverse stock construction for one block. -/

def made (x : Point d) (s : Stock) (t : ℕ) :=
  p.demand x t + s (t+1) - s t

structure Legal (x : Point d) (s : Stock) : Prop where
  stock : ∀ t, t ≤ 4*d → 0 ≤ s t ∧ s t ≤ p.H
  prod : ∀ t, t < 4*d → 0 ≤ p.made x s t ∧ p.made x s t ≤ p.q

def closures (x : Point d) (s : Stock) (t : ℕ) : ℤ := shut (p.made x s t)

def labels (x : Point d) (s : Stock) : ℕ → ℤ
  | 0 => 0
  | i+1 => labels x s i + p.closures x s i - base i

def step (z : ℕ → ℤ) (i : ℕ) := base i + z (i+1) - z i

def Segments (x : Point d) (z : ℕ → ℤ) : Prop :=
  ∀ a c, a ≤ c → c ≤ 4*d →
    p.q*((z c:ℝ)-z a) ≤ p.H + p.vertex x c - p.vertex x a

structure Valid (x : Point d) (z : ℕ → ℤ) : Prop where
  binary : ∀ i, i < 4*d → step z i = 0 ∨ step z i = 1
  spans : p.Segments x z

theorem label_step (x : Point d) (s : Stock) (i : ℕ) :
    step (p.labels x s) i = p.closures x s i := by
  unfold step
  rw [labels]
  ring

theorem cap_of_plan {s : Stock} (hs : p.Legal x s) (ht : t < 4*d) :
    p.made x s t ≤ p.q*(1-(p.closures x s t:ℝ)) := by
  unfold closures shut
  split
  · rename_i eq
    simp [eq]
  · simpa using (hs.prod t ht).2

theorem segment_necessity {s : Stock} (hs : p.Legal x s) :
    p.Valid x (p.labels x s) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [p.label_step]
    exact shut_mem _
  let w (i : ℕ) := s i + p.q*(p.labels x s i:ℝ) - p.vertex x i
  have decrease (i : ℕ) (hi : i < 4*d) : w (i+1) ≤ w i := by
    have h := p.cap_of_plan hs hi
    unfold made demand at h
    dsimp only [w]
    rw [labels]
    push_cast
    linarith
  intro a c ac hc
  have h : w c ≤ w a := by
    induction c, ac using Nat.le_induction with
    | base => exact le_rfl
    | succ c _ ih => exact (decrease c hc).trans (ih (by omega))
  dsimp only [w] at h
  linarith [(hs.stock a (ac.trans hc)).2,(hs.stock c hc).1]

private theorem suffix_floor (f : ℕ → ℝ) (n : ℕ) :
    ∃ u : ℕ → ℝ, ∀ t, t ≤ n →
      (∃ i, t ≤ i ∧ i ≤ n ∧ u t = f i) ∧ (∀ j, t ≤ j → j ≤ n → u t ≤ f j) := by
  classical
  have choose (t : ℕ) : ∃ i, t ≤ n → t ≤ i ∧ i ≤ n ∧ ∀ j, t ≤ j → j ≤ n → f i ≤ f j := by
    by_cases ht : t ≤ n
    · obtain ⟨i,mem,h⟩ := exists_min_image (Icc t n) f ⟨t,mem_Icc.mpr ⟨le_rfl,ht⟩⟩
      exact ⟨i,fun _ => ⟨(mem_Icc.mp mem).1,(mem_Icc.mp mem).2,
        fun j a b => h j (mem_Icc.mpr ⟨a,b⟩)⟩⟩
    · exact ⟨0,fun h => (ht h).elim⟩
  refine ⟨fun t => f (choose t).choose,fun t ht => ?_⟩
  obtain ⟨a,b,c⟩ := (choose t).choose_spec ht
  exact ⟨⟨_,a,b,rfl⟩,c⟩

/-- A feasible binary pattern is realized with zero terminal stock. Its incoming
stock lies in [0,H]. The edge output is exactly the backward minimum. -/
theorem segment_sufficiency {z : ℕ → ℤ} (f : p.Frame x) (h : p.Valid x z) :
    ∃ s : Stock, p.Legal x s ∧ s (4*d) = 0 ∧
      (∀ t, t < 4*d → p.closures x s t = step z t) ∧
      ∀ t, t < 4*d →
        s t = max 0 (s (t+1) + p.demand x t - p.q*(1-(step z t:ℝ))) := by
  let w (i : ℕ) := p.vertex x i - p.q * (z i:ℝ)
  obtain ⟨u,hu⟩ := suffix_floor w (4*d)
  let s (i : ℕ) := w i - u i
  have bounds (i : ℕ) (hi : i ≤ 4*d) : 0 ≤ s i ∧ s i ≤ p.H := by
    refine ⟨sub_nonneg.mpr ((hu i hi).2 i le_rfl hi),?_⟩
    obtain ⟨j,a,b,e⟩ := (hu i hi).1
    dsimp only [s]
    rw [e]
    dsimp only [w]
    linarith [h.spans i j a b]
  have edge (i : ℕ) (hi : i < 4*d) :
      p.made x s i = min (p.q*(1-(step z i:ℝ))) (s (i+1)+p.demand x i) := by
    obtain ⟨j,ij,jb,e⟩ := (hu i hi.le).1
    obtain ⟨k,ik,kb,e'⟩ := (hu (i+1) hi).1
    have mon : u i ≤ u (i+1) := e' ▸ (hu i hi.le).2 k (by omega) kb
    have id : p.made x s i = p.q*(1-(step z i:ℝ)) + u i - u (i+1) := by
      dsimp only [made,demand,s,w,step]
      push_cast
      ring
    apply le_antisymm
    · apply le_min
      · linarith
      · unfold made
        linarith [(bounds i hi.le).1]
    · by_cases eq : j = i
      · have empty : s i = 0 := sub_eq_zero.mpr (by rw [e,eq])
        exact (min_le_right _ _).trans (by unfold made; rw [empty]; linarith)
      · have rev : u (i+1) ≤ u i := by rw [e]; exact (hu (i+1) hi).2 j (by omega) jb
        exact (min_le_left _ _).trans (by linarith)
  have open_or_closed (i : ℕ) (hi : i < 4*d) :
      (0 ≤ p.made x s i ∧ p.made x s i ≤ p.q) ∧ p.closures x s i = step z i := by
    have hp : 0 < s (i+1)+p.demand x i :=
      add_pos_of_nonneg_of_pos (bounds (i+1) hi).1 (p.demand_bounds f hi).1
    unfold closures shut
    rw [edge i hi]
    rcases h.binary i hi with op | cl
    · simp only [op,Int.cast_zero,sub_zero,mul_one]
      have hh := lt_min p.qpos hp
      exact ⟨⟨hh.le,min_le_left _ _⟩,if_neg hh.ne'⟩
    · simp [cl,min_eq_left hp.le,p.qpos.le]
  refine ⟨s,⟨bounds,fun i hi => (open_or_closed i hi).1⟩,?_,
    fun i hi => (open_or_closed i hi).2,?_⟩
  · obtain ⟨j,a,b,e⟩ := (hu (4*d) le_rfl).1
    exact sub_eq_zero.mpr (by rw [e,le_antisymm a b])
  · intro i hi
    have e := edge i hi
    unfold made at e
    rcases le_total (p.q*(1-(step z i:ℝ))) (s (i+1)+p.demand x i) with a | b
    · rw [min_eq_left a] at e
      rw [max_eq_right (by linarith)]
      linarith
    · rw [min_eq_right b] at e
      rw [max_eq_left (by linarith)]
      linarith

theorem segment_iff (f : p.Frame x) (e : ℕ → ℤ) :
    (∃ s : Stock, p.Legal x s ∧ s (4*d) = 0 ∧
      ∀ t, t < 4*d → p.closures x s t = e t) ↔
    ∃ z : ℕ → ℤ, p.Valid x z ∧ ∀ t, t < 4*d → step z t = e t := by
  constructor
  · rintro ⟨s,hs,_,h⟩
    exact ⟨p.labels x s,p.segment_necessity hs,fun i hi => (p.label_step x s i).trans (h i hi)⟩
  · rintro ⟨z,h,hz⟩
    obtain ⟨s,hs,se,he,_⟩ := p.segment_sufficiency f h
    exact ⟨s,hs,se,fun i hi => (he i hi).trans (hz i hi)⟩

/-! Forward stock recurrence, independently of the suffix witness.
Initial stock can vary in [0,H] in this local calculation. -/

section Forward

variable {z : ℕ → ℤ}

def capacity (z : ℕ → ℤ) (i : ℕ) := p.q * (1-(step z i:ℝ))

def reachMax (x : Point d) (z : ℕ → ℤ) : ℕ → ℝ
  | 0 => p.H
  | i+1 => min p.H (reachMax x z i + p.capacity z i - p.demand x i)

/-- Reachability with permission to produce up to capacity. Its reachable
endpoint is a real number, not a multiple of the batch size. -/
def Reach (x : Point d) (z : ℕ → ℤ) : ℕ → ℝ → Prop
  | 0, y => 0 ≤ y ∧ y ≤ p.H
  | i+1, y => 0 ≤ y ∧ y ≤ p.H ∧ ∃ u, Reach x z i u ∧
      0 ≤ p.demand x i+y-u ∧ p.demand x i+y-u ≤ p.capacity z i

theorem reach_iff (f : p.Frame x) (bin : ∀ i, i < 4*d → step z i = 0 ∨ step z i = 1)
    (ht : t ≤ 4*d) (y : ℝ) :
    p.Reach x z t y ↔ (∀ i ≤ t, 0 ≤ p.reachMax x z i) ∧ 0 ≤ y ∧ y ≤ p.reachMax x z t := by
  induction t generalizing y with
  | zero => simp [Reach,reachMax,p.hpos.le]
  | succ t ih =>
    rw [Reach]
    have cap : 0 ≤ p.capacity z t := by
      unfold capacity
      rcases bin t ht with h|h <;> simp [h,p.qpos.le]
    have dem := (p.demand_bounds f ht).1
    constructor
    · rintro ⟨ny,hy,u,h,_,le⟩
      obtain ⟨prevNonneg,_,hu⟩ := (ih (by omega) u).mp h
      have endLe : y ≤ p.reachMax x z (t+1) := by
        rw [reachMax]
        exact le_min hy (by linarith)
      refine ⟨?_,ny,endLe⟩
      intro i hi
      rcases hi.eq_or_lt with eq|lt
      · rw [eq]
        exact ny.trans endLe
      · exact prevNonneg i (by omega)
    · rintro ⟨prevNonneg,ny,hy⟩
      rw [reachMax,le_min_iff] at hy
      let u := max 0 (p.demand x t + y - p.capacity z t)
      have nu : 0 ≤ u := le_max_left _ _
      have upper : u ≤ p.reachMax x z t :=
        max_le (prevNonneg t (by omega)) (by linarith)
      have ok := (ih (by omega) u).mpr ⟨fun i hi => prevNonneg i (by omega),nu,upper⟩
      refine ⟨ny,hy.1,u,ok,?_,?_⟩
      · apply sub_nonneg.mpr
        exact max_le (by linarith) (by linarith)
      · have bound : p.demand x t + y - p.capacity z t ≤ u := le_max_right _ _
        linarith

/-- Expanding the clipped upper endpoint as all segment inequalities.
The formula still holds after a negative endpoint. -/
theorem expanded (x : Point d) (z : ℕ → ℤ) (t : ℕ) (a : ℝ) :
    a ≤ p.reachMax x z t ↔
      ∀ j ≤ t, a + p.q*((z t:ℝ)-z j) ≤ p.H+p.vertex x t-p.vertex x j := by
  induction t generalizing a with
  | zero => simp [reachMax]
  | succ t ih =>
    have shift : a ≤ p.reachMax x z t + p.capacity z t - p.demand x t ↔
        a + p.demand x t - p.capacity z t ≤ p.reachMax x z t := by
      constructor <;> intro <;> linarith
    rw [reachMax,le_min_iff,shift,ih]
    unfold demand capacity step
    push_cast
    constructor
    · rintro ⟨lim,h⟩ j hj
      rcases hj.eq_or_lt with eq|lt
      · rw [eq]
        linarith
      · linarith [h j (by omega)]
    · intro h
      constructor
      · linarith [h (t+1) le_rfl]
      · intro j hj
        linarith [h j (by omega)]

theorem recurrence_iff (f : p.Frame x) (bin : ∀ i, i < 4*d → step z i = 0 ∨ step z i = 1) :
    p.Reach x z (4*d) 0 ↔ p.Segments x z := by
  rw [p.reach_iff f bin le_rfl]
  constructor
  · rintro ⟨ok,_,_⟩ i j le hj
    simpa using (p.expanded x z j 0).mp (ok j hj) i le
  · intro seg
    have ok (j : ℕ) (hj : j ≤ 4*d) : 0 ≤ p.reachMax x z j := by
      apply (p.expanded x z j 0).mpr
      intro i le
      simpa using seg i j le hj
    exact ⟨ok,le_rfl,ok _ le_rfl⟩

/-- From reachability under permissions to an actual production witness
realizing the very same closure mask and an empty exit. -/
theorem exact_of_reach (f : p.Frame x) (bin : ∀ i, i < 4*d → step z i = 0 ∨ step z i = 1)
    (reach : p.Reach x z (4*d) 0) :
    ∃ s, p.Legal x s ∧ s (4*d) = 0 ∧ ∀ t, t < 4*d → p.closures x s t = step z t := by
  obtain ⟨s,hs,e,m,_⟩ := p.segment_sufficiency f
    (z:=z) ⟨bin,(p.recurrence_iff f bin).mp reach⟩
  exact ⟨s,hs,e,m⟩

end Forward

/-! Independent upper and lower certificates in one block. -/

def save (x : Point d) (s : Stock) := savings d (p.closures x s)

theorem save_formula {s : Stock} {z : ℕ → ℤ} (π : Rank d)
    (e : ∀ i, i < 4*d → p.closures x s i = step z i) :
    p.save x s = benchmark d +
      ∑ i : Fin d, ((z (R (π i)):ℝ) - z (L i)) := by
  apply gains
  intro i hi
  rw [e i hi,step]
  ring

theorem baseline (f : p.Frame x) :
    ∃ s, p.Legal x s ∧ s (4*d) = 0 ∧ p.save x s = benchmark d := by
  have ok : p.Valid x (fun _ => 0) := by
    constructor
    · intro i _
      unfold step base
      split <;> simp
    · intro a b ab hb
      simp only [Int.cast_zero,sub_self,mul_zero]
      linarith [(p.v_bounds f (ab.trans hb)).2, (p.v_bounds f hb).1]
  obtain ⟨s,hs,se,h,_⟩ := p.segment_sufficiency f ok
  exact ⟨s,hs,se,by rw [p.save_formula (Equiv.refl _) h]; simp⟩

/-- Arbitrary incoming stock in [0,H] and no restriction on outgoing stock. -/
theorem rank_bound {s : Stock} (legal : p.Legal x s)
    (strict : ∀ i, p.low (π i) < x i) : p.save x s ≤ benchmark d := by
  let z := p.labels x s
  have rise (i : Fin d) : z (R (π i)) ≤ z (L i) := by
    obtain ⟨ab,hb⟩ := LR i (π i)
    have h := (p.segment_necessity legal).spans _ _ ab.le hb
    rw [p.vL,p.vR] at h
    by_contra! bad
    have one : (1:ℝ) ≤ (z (R (π i)):ℝ)-z (L i) := by
      exact_mod_cast (show (1:ℤ) ≤ z (R (π i))-z (L i) by omega)
    have bound := mul_le_mul_of_nonneg_left one p.qpos.le
    unfold z at bound
    linarith [strict i]
  rw [p.save_formula π (z:=z) (fun i _ => (p.label_step x s i).symm)]
  exact add_le_of_nonpos_right (sum_nonpos (fun i _ =>
    sub_nonpos.mpr (Int.cast_le.mpr (rise i))))

def mark (x : Point d) (u : ℝ) (t : ℕ) : ℤ :=
  if p.vertex x t ≤ u then 1 else 0

def change (x : Point d) (u : ℝ) (t : ℕ) : ℤ := -p.mark x u t

theorem mark_cases (x : Point d) (u : ℝ) (t : ℕ) :
    p.mark x u t = 0 ∨ p.mark x u t = 1 := by
  unfold mark
  split <;> simp

theorem mark_binary (x : Point d) {u : ℝ} (hu : 0 ≤ u) (i : ℕ) :
    step (p.change x u) i = 0 ∨ step (p.change x u) i = 1 := by
  have zero (j : ℕ) (hj : j%2 = 1) : p.mark x u j = 1 := by
    rw [mark,p.vOdd x hj,if_pos hu]
  unfold step change base
  by_cases he : i%2 = 0
  · rw [if_pos he,zero (i+1) (by omega)]
    have := p.mark_cases x u i
    omega
  · rw [if_neg he,zero i (by omega)]
    have := p.mark_cases x u (i+1)
    omega

theorem left_lower (box : p.Box π x) (k : Fin d) (face : x k = p.low (π k))
    (i : Fin d) (h : π i ≤ π k) : x i ≤ p.low (π k) := by
  rcases lt_or_eq_of_le h with lt|eq
  · unfold low
    linarith [(box i).2,p.apart lt,p.hs]
  · simpa only [π.injective eq] using face.le

theorem left_upper (box : p.Box π x) (k i : Fin d) (h : π k < π i) :
    p.low (π k) + (p.q-p.H) ≤ x i := by
  have a := (box i).1
  unfold low at a ⊢
  linarith [a,p.apart h,p.small,p.hs]

theorem right_lower (k i : Fin d) (h : i < k) :
    p.q-p.H + p.low i ≤ p.low k := by
  unfold low
  linarith [p.apart h,p.small,p.hs]

theorem right_upper (k i : Fin d) (h : k ≤ i) :
    p.low k + (p.q-p.H) ≤ p.q-p.H + p.low i := by
  unfold low
  rcases lt_or_eq_of_le h with lt|rfl
  · linarith [p.apart lt,p.hs]
  · linarith

/-- The ranks up to and including π k form a prefix at or below the lower threshold. The
rest of the left vertices leave enough room for the extra closure. -/
structure Cut (π : Rank d) (x : Point d) (k : Fin d) : Prop where
  early : ∀ i, π i ≤ π k → x i ≤ p.low (π k)
  late : ∀ i, π k < π i → p.low (π k) + (p.q-p.H) ≤ x i

theorem face_cut (box : p.Box π x) (k : Fin d) (face : x k = p.low (π k)) :
    p.Cut π x k :=
  ⟨p.left_lower box k face,p.left_upper box k⟩

/-- Separation remains weak at exact equality of two neighboring offsets. -/
theorem separation {k : Fin d} (cut : p.Cut π x k)
    (ht : t ≤ 4*d) :
    p.vertex x t ≤ p.low (π k) ∨ p.low (π k) + (p.q-p.H) ≤ p.vertex x t := by
  by_cases even : t%2 = 0
  · rcases classify ht even with ⟨i,rfl⟩|rfl|⟨i,rfl⟩
    · rw [p.vL]
      rcases le_or_gt (π i) (π k) with a|a
      · exact Or.inl (cut.early i a)
      · exact Or.inr (cut.late i a)
    · rw [p.vA]
      right
      unfold low anchor
      linarith [p.center_bounds (π k),p.small,p.hs]
    · rw [p.vR]
      rcases lt_or_ge i (π k) with a|a
      · exact Or.inl (p.right_lower _ _ a)
      · exact Or.inr (p.right_upper _ _ a)
  · left
    rw [p.vOdd x (by omega : t%2 = 1),low]
    linarith [p.center_bounds (π k),p.hs]

theorem change_valid {k : Fin d} (f : p.Frame x) (cut : p.Cut π x k) :
    p.Valid x (p.change x (p.low (π k))) := by
  refine ⟨fun i _ => p.mark_binary x ?_ i,?_⟩
  · unfold low
    linarith [p.center_bounds (π k),p.hs]
  intro a b ab hb
  have nonneg : 0 ≤ p.H + p.vertex x b - p.vertex x a := by
    linarith [(p.v_bounds f (ab.trans hb)).2,(p.v_bounds f hb).1]
  unfold change mark
  rcases p.separation cut hb with a|a <;>
    split <;> split <;> push_cast <;> linarith [p.qpos]

theorem mark_difference {k : Fin d} (cut : p.Cut π x k)
    (i : Fin d) :
    (p.change x (p.low (π k)) (R (π i)):ℝ) - p.change x (p.low (π k)) (L i)
      = if i=k then 1 else 0 := by
  unfold change mark
  rw [p.vR,p.vL]
  rcases lt_trichotomy (π i) (π k) with a|a|a
  · have ne : i ≠ k := fun e => a.ne (congrArg π e)
    rw [if_pos (p.right_lower _ _ a),if_pos (cut.early i a.le),if_neg ne]
    norm_num
  · have same := π.injective a
    subst i
    rw [if_neg (by linarith [p.gap]),if_pos (cut.early k le_rfl),if_pos rfl]
    norm_num
  · have ne : i ≠ k := fun e => a.ne (congrArg π e.symm)
    have h : p.low (π k) < p.q-p.H+p.low (π i) := by
      linarith [p.right_upper _ _ a.le,p.gap]
    have h' : p.low (π k) < x i := by linarith [cut.late i a,p.gap]
    rw [if_neg (not_le.mpr h),if_neg (not_le.mpr h'),if_neg ne]
    norm_num

/-- One block improves by exactly one unscaled unit, with actual positive
production on every nonclosed period and an empty exit. -/
theorem cut_witness {k : Fin d} (f : p.Frame x) (cut : p.Cut π x k) :
    ∃ s, p.Legal x s ∧ s (4*d) = 0 ∧ p.save x s = benchmark d + 1 := by
  have h := p.change_valid f cut
  obtain ⟨s,hs,se,e,_⟩ := p.segment_sufficiency f h
  refine ⟨s,hs,se,?_⟩
  rw [p.save_formula π e]
  simp_rw [p.mark_difference cut]
  simp

theorem face_witness (box : p.Box π x) (k : Fin d) (face : x k = p.low (π k)) :
    ∃ s, p.Legal x s ∧ s (4*d) = 0 ∧ p.save x s = benchmark d + 1 :=
  p.cut_witness (p.frame_of_box box) (p.face_cut box k face)

end Data

/-! A single, physically connected horizon. Rows are indexed by group,
reflection flag, and local period. The spare periods occur at the end.
The only redundant coordinates of a stock function are out-of-range sites. -/

inductive Site (B : ℕ)
  | origin
  | half (a : Key B)
  | main (a : Key B) (t : ℕ)
  | tail (t : ℕ)

abbrev Path (B : ℕ) := Site B → ℝ
abbrev Local (d : ℕ) := Bool ⊕ Fin (4*d)
abbrev Period (d B r : ℕ) := (Key B × Local d) ⊕ Fin r

def horizon (d B r : ℕ) : ℕ := 2*B*(4*d+2)+r
def helpers (B r : ℕ) : ℕ := 4*B+r

theorem num_periods (d B r : ℕ) :
    Fintype.card (Period d B r) = horizon d B r := by
  simp [Period,Key,Local,horizon]
  ring

theorem sum_periods (f : Period d B r → ℝ) :
    ∑ i, f i =
      (∑ a : Key B, (f (.inl (a,.inl true)) + f (.inl (a,.inl false)) +
        ∑ j : Fin (4*d), f (.inl (a,.inr j)))) + ∑ i : Fin r, f (.inr i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type,Fintype.sum_bool]

def boundary (d B t : ℕ) : Site B :=
  if h : 0 < t ∧ t ≤ B then
    .main (⟨t-1,by omega⟩,true) (4*d)
  else .origin

@[simp] theorem boundary_zero (d B : ℕ) : boundary d B 0 = .origin := by
  simp [boundary]

theorem boundary_succ (d : ℕ) (i : Fin B) :
    boundary d B (i.val+1) = .main (i,true) (4*d) := by
  rw [boundary,dif_pos (by omega)]
  simp

def incoming (d : ℕ) (a : Key B) : Site B :=
  if a.2 then .main (a.1,false) (4*d) else boundary d B a.1.val

def tailAt (d B t : ℕ) : Site B :=
  if t=0 then boundary d B B else .tail t

def track (s : Path B) (a : Key B) : Stock := fun t => s (.main a t)

structure Row (B : ℕ) where
  start : Site B
  stop : Site B
  need : ℝ
  fee : ℝ

def Row.output (w : Row B) (s : Path B) := w.need + s w.stop - s w.start
def Row.spent (w : Row B) (s : Path B) :=
  w.output s + s w.stop + w.fee*(1-(shut (w.output s):ℝ))
def Row.saved (w : Row B) (s : Path B) :=
  w.fee*(shut (w.output s):ℝ)

theorem Row.split (w : Row B) (s : Path B) :
    w.need+w.fee-w.spent s = w.saved s - s w.stop - (s w.stop-s w.start) := by
  unfold Row.spent Row.saved Row.output
  ring

namespace Data

variable (p : Data d) {X : Product B d} {ρ : Orders B d} {s : Path B}

def sizeFee (B r : ℕ) : ℝ := 1+(helpers B r:ℝ)+(horizon d B r:ℝ)*p.H
def threshold (B r : ℕ) : ℝ :=
  p.sizeFee B r * ((2*(B:ℝ))*benchmark d) + (helpers B r:ℝ)

theorem sizeFee_pos (B r : ℕ) : 0 < p.sizeFee B r := by
  unfold sizeFee
  linarith [Nat.cast_nonneg (α:=ℝ) (helpers B r),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (horizon d B r)) p.hpos.le]

def side (X : Product B d) (a : Key B) : Point d :=
  if a.2 then p.reflect (X a.1) else X a.1

def pairing (ρ : Orders B d) (a : Key B) : Rank d :=
  if a.2 then rev (ρ a.1) else ρ a.1

def Entire (X : Product B d) := ∀ i, p.Frame (X i)

theorem side_frame (f : p.Entire X) (a : Key B) : p.Frame (p.side X a) := by
  unfold side
  split
  · exact p.frame_reflect (f _)
  · exact f _

/-- One common stock limit H, unit production and unit holding rates.
Helper 0 starts at the preceding end stock. Helper 1 ends at local vertex 0. -/
def row (r : ℕ) (X : Product B d) : Period d B r → Row B
  | .inl (a,.inl false) => ⟨incoming d a,.half a,p.q-p.H/2,1⟩
  | .inl (a,.inl true) => ⟨.half a,.main a 0,p.q-p.H/2,1⟩
  | .inl (a,.inr j) => ⟨.main a j.val,.main a (j.val+1),
      p.demand (p.side X a) j.val,p.sizeFee B r * weight d j.val⟩
  | .inr j => ⟨tailAt d B j.val,tailAt d B (j.val+1),p.q/2,1⟩

theorem inputs (f : p.Entire X) (i : Period d B r) :
    0 < (p.row r X i).need ∧ (p.row r X i).need < p.q ∧ 0 < (p.row r X i).fee := by
  rcases i with ⟨a,(_|j)⟩|i
  · rename_i b
    cases b <;> simp only [row] <;> constructor <;>
      first | linarith [p.hpos,p.gap] | constructor <;> linarith [p.hpos,p.gap]
  · have h := p.demand_bounds (p.side_frame f a) j.isLt
    exact ⟨h.1,h.2,mul_pos (p.sizeFee_pos B r) (weight_pos p.hd j.isLt)⟩
  · simp only [row]
    exact ⟨by linarith [p.qpos],by linarith [p.qpos],zero_lt_one⟩

structure Feasible (r : ℕ) (X : Product B d) (s : Path B) : Prop where
  start : s .origin = 0
  stop : s (tailAt d B r) = 0
  stock : ∀ t, 0 ≤ s t ∧ s t ≤ p.H
  produce : ∀ i, 0 ≤ (p.row r X i).output s ∧ (p.row r X i).output s ≤ p.q

theorem extract (f : p.Feasible r X s) (a : Key B) :
    p.Legal (p.side X a) (track s a) := by
  refine ⟨fun t _ => f.stock (.main a t),fun t ht => ?_⟩
  exact f.produce (.inl (a,.inr ⟨t,ht⟩))

def nominal (r : ℕ) (X : Product B d) :=
  ∑ i, ((p.row r X i).need+(p.row r X i).fee)
def cost (r : ℕ) (X : Product B d) (s : Path B) :=
  ∑ i, (p.row r X i).spent s
def credit (r : ℕ) (X : Product B d) (s : Path B) :=
  ∑ i, (p.row r X i).saved s
def stocks (r : ℕ) (X : Product B d) (s : Path B) :=
  ∑ i, s (p.row r X i).stop
def mainSum (X : Product B d) (s : Path B) :=
  ∑ a : Key B, p.save (p.side X a) (track s a)

theorem stock_bounds (f : p.Feasible r X s) :
    0 ≤ p.stocks r X s ∧ p.stocks r X s ≤ (horizon d B r:ℝ)*p.H := by
  constructor
  · exact sum_nonneg (fun i _ => (f.stock _).1)
  · have le := sum_le_card_nsmul (univ : Finset (Period d B r))
      (fun i => s (p.row r X i).stop) p.H (fun _ _ => (f.stock _).2)
    rw [card_univ,num_periods,nsmul_eq_mul] at le
    exact le

private theorem across_groups (s : Path B) :
    (∑ a : Key B, (s (.main a (4*d))-s (incoming d a))) =
    s (boundary d B B)-s .origin := by
  rw [Fintype.sum_prod_type]
  have eq (i : Fin B) :
      ∑ b : Bool, (s (.main (i,b) (4*d))-s (incoming d (i,b))) =
      s (boundary d B (i.val+1)) - s (boundary d B i.val) := by
    rw [Fintype.sum_bool,boundary_succ]
    simp only [incoming,if_true,Bool.false_eq_true,if_false]
    ring
  simp_rw [eq]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => s (boundary d B (i+1))-s (boundary d B i)) B,
    sum_range_sub (fun i => s (boundary d B i)),boundary_zero]

theorem telescopes (f : p.Feasible r X s) :
    (∑ i, (s (p.row r X i).stop - s (p.row r X i).start)) = 0 := by
  rw [sum_periods]
  have main (a : Key B) :
      (∑ i : Fin (4*d), (s (.main a (i.val+1))-s (.main a i.val))) =
        s (.main a (4*d))-s (.main a 0) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun t => s (.main a (t+1))-s (.main a t)) (4*d),
      sum_range_sub (fun t => s (.main a t))]
  have aux (a : Key B) :
      s (.main a 0) - s (.half a) + (s (.half a) - s (incoming d a)) +
      (s (.main a (4*d)) - s (.main a 0)) = s (.main a (4*d)) - s (incoming d a) := by
    ring
  simp only [row,main,aux]
  rw [across_groups,Fin.sum_univ_eq_sum_range
    (fun t => s (tailAt d B (t+1))-s (tailAt d B t)) r,
    sum_range_sub (fun t => s (tailAt d B t)),f.start,f.stop]
  simp [tailAt]

theorem original_bill (f : p.Feasible r X s) :
    p.nominal r X - p.cost r X s = p.credit r X s - p.stocks r X s := by
  unfold nominal cost credit stocks
  rw [← sum_sub_distrib]
  simp_rw [Row.split]
  rw [sum_sub_distrib,sum_sub_distrib,p.telescopes f,sub_zero]

private theorem saved_bounds (w : Row B) (s : Path B) (h : w.fee = 1) :
    0 ≤ w.saved s ∧ w.saved s ≤ 1 := by
  unfold Row.saved
  rcases shut_mem (w.output s) with e|e <;> simp [e,h]

private theorem main_credit (r : ℕ) (X : Product B d) (s : Path B) (a : Key B) :
    (∑ j : Fin (4*d), (p.row r X (.inl (a,.inr j))).saved s) =
      p.sizeFee B r * p.save (p.side X a) (track s a) := by
  unfold save savings
  rw [← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [row,Row.saved,Row.output,track,closures,made,mul_assoc]

/-- Helper and spare periods can save between zero and a in total. -/
theorem credit_bounds (r : ℕ) (X : Product B d) (s : Path B) :
    p.sizeFee B r*p.mainSum X s ≤ p.credit r X s ∧
    p.credit r X s ≤ p.sizeFee B r*p.mainSum X s + (helpers B r:ℝ) := by
  let u (a : Key B) (j : Bool) := (p.row r X (.inl (a,.inl j))).saved s
  let v (i : Fin r) := (p.row r X (.inr i)).saved s
  have au (a : Key B) (j : Bool) : 0 ≤ u a j ∧ u a j ≤ 1 := by
    apply saved_bounds
    cases j <;> rfl
  have av (i : Fin r) : 0 ≤ v i ∧ v i ≤ 1 := saved_bounds _ _ rfl
  have hu : (∑ a, (u a true+u a false)) ≤ 4*(B:ℝ) := by
    have h := sum_le_card_nsmul univ (fun a => u a true+u a false) 2
      (fun a _ => by linarith [au a true,au a false])
    simp only [nsmul_eq_mul,card_univ,Key,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] at h
    linarith
  have hv : (∑ i, v i) ≤ (r:ℝ) := by
    simpa using sum_le_card_nsmul univ v 1 (fun i _ => (av i).2)
  have nonu : 0 ≤ ∑ a, (u a true+u a false) :=
    sum_nonneg fun a _ => add_nonneg (au a true).1 (au a false).1
  have nonv : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (av i).1
  have eq : p.credit r X s = (∑ a, (u a true+u a false)) +
      p.sizeFee B r * p.mainSum X s + ∑ i, v i := by
    unfold credit mainSum
    rw [sum_periods]
    simp_rw [p.main_credit]
    rw [sum_add_distrib,mul_sum]
  rw [eq,helpers]
  push_cast
  constructor <;> linarith

/-- Each block has an independent stock witness by inserting the two helper
periods. The same total cost definition applies to competitors that carry
arbitrary stock from one block to the next. -/
def assemble (d : ℕ) (z : Key B → Stock) : Path B
  | .origin => 0
  | .half a => z a 0 / 2
  | .main a t => if t ≤ 4*d then z a t else 0
  | .tail _ => 0

theorem assembled_boundary {z : Key B → Stock} (end0 : ∀ a, z a (4*d) = 0) (t : ℕ) :
    assemble d z (boundary d B t) = 0 := by
  unfold boundary
  split <;> simp [assemble,end0]

theorem assembled_incoming {z : Key B → Stock} (end0 : ∀ a, z a (4*d) = 0) (a : Key B) :
    assemble d z (incoming d a) = 0 := by
  unfold incoming
  split
  · simp [assemble,end0]
  · exact assembled_boundary end0 _

theorem assembled_tail {z : Key B → Stock} (end0 : ∀ a, z a (4*d) = 0) (t : ℕ) :
    assemble d z (tailAt d B t) = 0 := by
  unfold tailAt
  split
  · exact assembled_boundary end0 _
  · rfl

theorem assemble_ok (r : ℕ) {z : Key B → Stock}
    (leg : ∀ a, p.Legal (p.side X a) (z a)) (end0 : ∀ a, z a (4*d) = 0) :
    p.Feasible r X (assemble d z) := by
  refine ⟨rfl,assembled_tail end0 r,?_,?_⟩
  · intro v
    cases v with
    | origin | tail => exact ⟨le_rfl,p.hpos.le⟩
    | half a =>
      simp only [assemble]
      constructor <;> linarith [(leg a).stock 0 (by omega),p.hpos]
    | main a t =>
      simp only [assemble]
      split
      · exact (leg a).stock _ (by assumption)
      · exact ⟨le_rfl,p.hpos.le⟩
  · intro i
    rcases i with ⟨a,(j|t)⟩|t
    · have b := (leg a).stock 0 (by omega)
      cases j
      · simp only [row,Row.output,assembled_incoming end0]
        simp only [assemble]
        constructor <;> linarith [p.gap,p.hpos]
      · simp only [row,Row.output,assemble,zero_le,if_true]
        constructor <;> linarith [p.gap,p.hpos]
    · have h := (leg a).prod _ t.isLt
      simp only [row,Row.output,assemble,if_pos (show t.val + 1 ≤ 4*d from t.isLt),if_pos t.isLt.le]
      exact h
    · simp only [row,Row.output,assembled_tail end0]
      constructor <;> linarith [p.qpos]

theorem assemble_main {z : Key B → Stock} (X : Product B d) :
    p.mainSum X (assemble d z) = ∑ a, p.save (p.side X a) (z a) := by
  unfold mainSum save savings
  refine sum_congr rfl fun a _ => sum_congr rfl fun t ht => ?_
  have b := mem_range.mp ht
  simp only [closures,made,track,assemble,if_pos (show t+1 ≤ 4*d from b),if_pos b.le]

theorem full_frame (f : p.Entire X) (r : ℕ) :
    ∃ s, p.Feasible r X s := by
  have build (a : Key B) := p.baseline (p.side_frame f a)
  exact ⟨_,p.assemble_ok r (z:=fun a => (build a).choose)
    (fun a => (build a).choose_spec.1) (fun a => (build a).choose_spec.2.1)⟩

theorem sum_benchmark (d B : ℕ) :
    (∑ _ : Key B, benchmark d) = 2*(B:ℝ)*benchmark d := by
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool]
  push_cast
  ring

/-- This applies to every competitor, including a nonzero carry at a block join. -/
theorem upper (strict : ∀ a i, p.low (pairing ρ a i) < p.side X a i)
    (f : p.Feasible r X s) :
    p.nominal r X - p.cost r X s ≤ p.threshold B r := by
  have bound : p.mainSum X s ≤ 2*(B:ℝ)*benchmark d := by
    rw [← sum_benchmark]
    exact sum_le_sum (fun a _ => p.rank_bound (p.extract f a) (strict a))
  rw [p.original_bill f,threshold]
  exact (sub_le_self _ (p.stock_bounds f).1).trans ((p.credit_bounds r X s).2.trans
    (add_le_add_left (mul_le_mul_of_nonneg_left bound (p.sizeFee_pos B r).le) _))

/-- One chosen cut witnesses an improvement of at least one in the full
objective, after every holding charge and with all boundaries enforced. -/
theorem amplify (f : p.Entire X) (k : Key B) {i : Fin d}
    (cut : p.Cut π (p.side X k) i) (r : ℕ) :
    ∃ s, p.Feasible r X s ∧ p.threshold B r + 1 ≤ p.nominal r X - p.cost r X s := by
  have build (a : Key B) : ∃ z, p.Legal (p.side X a) z ∧ z (4*d) = 0 ∧
      p.save (p.side X a) z = benchmark d + if a = k then 1 else 0 := by
    by_cases e : a = k
    · subst a
      simp only [↓reduceIte]
      exact p.cut_witness (p.side_frame f k) cut
    · rw [if_neg e,add_zero]
      exact p.baseline (p.side_frame f a)
  let z := fun a => (build a).choose
  have legal := p.assemble_ok r (z:=z)
    (fun a => (build a).choose_spec.1) (fun a => (build a).choose_spec.2.1)
  have eq : p.mainSum X (assemble d z) = 2*(B:ℝ)*benchmark d + 1 := by
    rw [p.assemble_main]
    have sz (a : Key B) := (build a).choose_spec.2.2
    unfold z
    simp_rw [sz]
    rw [sum_add_distrib,sum_benchmark]
    simp
  refine ⟨_,legal,?_⟩
  rw [p.original_bill legal,threshold]
  have lb := (p.credit_bounds r X (assemble d z)).1
  rw [eq,mul_add,mul_one] at lb
  linarith [(p.stock_bounds legal).2,
    show p.sizeFee B r = 1+(helpers B r:ℝ)+(horizon d B r:ℝ)*p.H from rfl]

theorem improved (f : p.Entire X) (k : Key B) (box : p.Box π (p.side X k)) (i : Fin d)
    (face : p.side X k i = p.low (π i)) (r : ℕ) :
    ∃ s, p.Feasible r X s ∧ p.threshold B r + 1 ≤ p.nominal r X - p.cost r X s :=
  p.amplify f k (p.face_cut box i face) r

/-! Existence of a true minimum. For a fixed set of mandatory closures, take
coordinatewise infima of stock. Feasibility uses only difference inequalities.
Other setups may disappear, which cannot increase cost. -/

abbrev Mask (d B r : ℕ) := Period d B r → Bool

def mask (r : ℕ) (X : Product B d) (s : Path B) : Mask d B r :=
  fun i => if (p.row r X i).output s = 0 then true else false

def family (X : Product B d) (m : Mask d B r) : Set (Path B) :=
  {s | p.Feasible r X s ∧ ∀ i, m i = true → (p.row r X i).output s = 0}

def floorPath (X : Product B d) (m : Mask d B r) : Path B :=
  fun t => sInf ((fun s => s t) '' p.family X m)

variable {m : Mask d B r}

theorem in_family (f : p.Feasible r X s) : s ∈ p.family X (p.mask r X s) := by
  refine ⟨f,?_⟩
  intro i
  simp [mask]

theorem floor_nonneg (ne : (p.family X m).Nonempty) (t : Site B) :
    0 ≤ p.floorPath X m t := by
  apply le_csInf (ne.image (fun z => z t))
  rintro _ ⟨z,hz,rfl⟩
  exact (hz.1.stock t).1

theorem floor_le (a : s ∈ p.family X m) (t : Site B) : p.floorPath X m t ≤ s t := by
  apply csInf_le _ (Set.mem_image_of_mem (fun z => z t) a)
  refine ⟨0,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (hz.1.stock t).1

theorem floor_diff (ne : (p.family X m).Nonempty) (u v : Site B) (c : ℝ)
    (h : ∀ z ∈ p.family X m, z u ≤ z v + c) :
    p.floorPath X m u ≤ p.floorPath X m v + c := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (ne.image (fun z => z v))
  rintro _ ⟨z,hz,rfl⟩
  exact sub_le_iff_le_add.mpr ((p.floor_le hz u).trans (h z hz))

theorem floor_output (ne : (p.family X m).Nonempty) (w : Row B) (cap : ℝ)
    (h : ∀ z ∈ p.family X m, 0 ≤ w.output z ∧ w.output z ≤ cap) :
    0 ≤ w.output (p.floorPath X m) ∧ w.output (p.floorPath X m) ≤ cap := by
  unfold Row.output at *
  have lo := p.floor_diff ne w.start w.stop w.need (by
    intro z hz
    linarith [(h z hz).1])
  have hi := p.floor_diff ne w.stop w.start (cap-w.need) (by
    intro z hz
    linarith [(h z hz).2])
  constructor <;> linarith

theorem floor_family (ne : (p.family X m).Nonempty) :
    p.floorPath X m ∈ p.family X m := by
  obtain ⟨z,hz⟩ := id ne
  refine ⟨⟨le_antisymm ((p.floor_le hz _).trans_eq hz.1.start) (p.floor_nonneg ne _),
    le_antisymm ((p.floor_le hz _).trans_eq hz.1.stop) (p.floor_nonneg ne _),
    fun t => ⟨p.floor_nonneg ne t,(p.floor_le hz t).trans (hz.1.stock t).2⟩,
    fun i => p.floor_output ne _ _ (fun _ hs => hs.1.produce i)⟩,?_⟩
  intro i hi
  have h := p.floor_output ne (p.row r X i) 0 (fun _ hs => by rw [hs.2 i hi]; exact ⟨le_rfl,le_rfl⟩)
  exact le_antisymm h.2 h.1

theorem floor_cost (frame : p.Entire X) (f : p.Feasible r X s) :
    p.cost r X (p.floorPath X (p.mask r X s)) ≤ p.cost r X s := by
  let w := p.floorPath X (p.mask r X s)
  have hs := p.in_family f
  have hw : w ∈ p.family X (p.mask r X s) := p.floor_family ⟨s,hs⟩
  have hold : p.stocks r X w ≤ p.stocks r X s :=
    sum_le_sum (fun _ _ => p.floor_le hs _)
  have credit : p.credit r X s ≤ p.credit r X w := by
    apply sum_le_sum
    intro i _
    unfold Row.saved
    apply mul_le_mul_of_nonneg_left _ (p.inputs frame i).2.2.le
    by_cases h : (p.row r X i).output s = 0
    · rw [h,hw.2 i (by simp [mask,h])]
    · unfold shut
      rw [if_neg h]
      split <;> norm_num
  change p.cost r X w ≤ p.cost r X s
  linarith [p.original_bill f,p.original_bill hw.1]

def costs (r : ℕ) (X : Product B d) :=
  {v | ∃ s, p.Feasible r X s ∧ p.cost r X s = v}

def value (r : ℕ) (X : Product B d) := sInf (p.costs r X)

theorem minimum (frame : p.Entire X) (r : ℕ) : IsLeast (p.costs r X) (p.value r X) := by
  classical
  let masks := (univ : Finset (Mask d B r)).filter (fun u => (p.family X u).Nonempty)
  have ok {z : Path B} (f : p.Feasible r X z) : p.mask r X z ∈ masks :=
    mem_filter.mpr ⟨mem_univ _,z,p.in_family f⟩
  obtain ⟨z,hz⟩ := p.full_frame frame r
  obtain ⟨u,hu,best⟩ := exists_min_image masks (fun u => p.cost r X (p.floorPath X u))
    ⟨_,ok hz⟩
  have least : IsLeast (p.costs r X) (p.cost r X (p.floorPath X u)) := by
    refine ⟨⟨_,(p.floor_family (mem_filter.mp hu).2).1,rfl⟩,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact (best _ (ok ha)).trans (p.floor_cost frame ha)
  rw [value,least.csInf_eq]
  exact least

/-- The decision set uses just the optimal final cost. -/
def accepted (B r : ℕ) : Set (Product B d) :=
  {X | p.Entire X ∧ p.nominal r X - p.value r X ≤ p.threshold B r}

theorem test_iff (frame : p.Entire X) (r : ℕ) :
    X ∈ p.accepted B r ↔
      ∀ s, p.Feasible r X s → p.nominal r X - p.cost r X s ≤ p.threshold B r := by
  have h := p.minimum frame r
  constructor
  · intro a z hz
    exact (sub_le_sub_left (h.2 (show p.cost r X z ∈ p.costs r X from ⟨_,hz,rfl⟩)) _).trans a.2
  · intro a
    obtain ⟨z,hz,hv⟩ := h.1
    exact ⟨frame,by rw [← hv]; exact a z hz⟩

/-! Product boxes, with a separate permutation for each group. The entire
open box will be a component, not just a neighborhood of a chosen point. -/

def point (ρ : Orders B d) : Product B d := fun g i => p.center (ρ g i)

def boxSet (ρ : Orders B d) : Set (Product B d) := {X | ∀ g, p.Box (ρ g) (X g)}

def inside (ρ : Orders B d) : Set (Product B d) :=
  {X | ∀ g i, p.low (ρ g i) < X g i ∧ X g i < p.center (ρ g i)+p.σ}

theorem inside_point (ρ : Orders B d) : p.point ρ ∈ p.inside ρ := by
  intro g i
  unfold point low
  constructor <;> linarith [p.hs]

theorem inside_subset (ρ : Orders B d) : p.inside ρ ⊆ p.boxSet ρ :=
  fun _ a g i => ⟨(a g i).1.le,(a g i).2.le⟩

theorem box_frame (box : X ∈ p.boxSet ρ) : p.Entire X := fun g => p.frame_of_box (box g)

theorem inside_accepted (ρ : Orders B d) (r : ℕ) : p.inside ρ ⊆ p.accepted B r := by
  intro Y h
  rw [p.test_iff (p.box_frame (p.inside_subset ρ h))]
  intro z hz
  apply p.upper (ρ:=ρ) _ hz
  rintro ⟨g,b⟩ i
  cases b
  · exact (h g i).1
  · change p.low (rev (ρ g) i) < p.reflect (Y g) i
    simp only [low,rev,Equiv.trans_apply,p.reversed,reflect]
    linarith [(h g i).2]

theorem point_accepted (ρ : Orders B d) (r : ℕ) : p.point ρ ∈ p.accepted B r :=
  p.inside_accepted ρ r (p.inside_point ρ)

theorem no_boundary (test : X ∈ p.accepted B r) (box : X ∈ p.boxSet ρ) :
    X ∈ p.inside ρ := by
  have bound := (p.test_iff test.1 r).mp test
  intro g i
  obtain ⟨lo,hi⟩ := box g i
  constructor
  · by_contra! h
    obtain ⟨z,hz,gain⟩ := p.improved test.1 (g,false) (box g) i (le_antisymm h lo) r
    linarith [bound z hz]
  · by_contra! h
    have face := p.reflect_face (π:=ρ g) (x:=X g) i (le_antisymm hi h)
    obtain ⟨z,hz,gain⟩ := p.improved test.1 (g,true) (p.box_reflect (box g)) i face r
    linarith [bound z hz]

theorem unique_box {τ : Orders B d} (a : X ∈ p.boxSet ρ) (b : X ∈ p.boxSet τ) : ρ = τ := by
  funext g
  apply Equiv.ext
  intro i
  have h := a g i
  have k := b g i
  unfold low at h k
  rcases lt_trichotomy (ρ g i) (τ g i) with lt|eq|gt
  · linarith [p.hs,p.apart lt]
  · exact eq
  · linarith [p.hs,p.apart gt]

theorem inside_open (ρ : Orders B d) : IsOpen (p.inside ρ) := by
  have eq : p.inside ρ = ⋂ g, ⋂ i,
      {Y : Product B d | p.low (ρ g i) < Y g i} ∩
      {Y : Product B d | Y g i < p.center (ρ g i)+p.σ} := by
    ext
    simp [inside]
  rw [eq]
  apply isOpen_iInter_of_finite
  intro g
  apply isOpen_iInter_of_finite
  intro i
  have c : Continuous (fun Y : Product B d => Y g i) :=
    (continuous_apply i).comp (continuous_apply g)
  exact (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)

theorem box_closed (ρ : Orders B d) : IsClosed (p.boxSet ρ) := by
  have eq : p.boxSet ρ = ⋂ g, ⋂ i,
      {Y : Product B d | p.low (ρ g i) ≤ Y g i} ∩
      {Y : Product B d | Y g i ≤ p.center (ρ g i)+p.σ} := by
    ext
    simp [boxSet,Box]
  rw [eq]
  apply isClosed_iInter
  intro g
  apply isClosed_iInter
  intro i
  have c : Continuous (fun Y : Product B d => Y g i) :=
    (continuous_apply i).comp (continuous_apply g)
  exact (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)

theorem component_inside (ρ : Orders B d) (r : ℕ) :
    connectedComponentIn (p.accepted B r) (p.point ρ) ⊆ p.inside ρ := by
  have dis : Disjoint (p.inside ρ) (p.boxSet ρ)ᶜ :=
    Set.disjoint_left.mpr (fun _ mx nx => nx (p.inside_subset ρ mx))
  have cover : connectedComponentIn (p.accepted B r) (p.point ρ) ⊆
      p.inside ρ ∪ (p.boxSet ρ)ᶜ := by
    intro Y hy
    by_cases h : Y ∈ p.boxSet ρ
    · exact Or.inl (p.no_boundary (connectedComponentIn_subset _ _ hy) h)
    · exact Or.inr h
  exact IsPreconnected.subset_left_of_subset_union
    (p.inside_open ρ) (p.box_closed ρ).isOpen_compl dis cover
    ⟨p.point ρ,mem_connectedComponentIn (p.point_accepted ρ r),p.inside_point ρ⟩
    isPreconnected_connectedComponentIn

private theorem between {a b x y u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b) :
    a < (1-u)*x+u*y ∧ (1-u)*x+u*y < b := by
  rcases hu.1.eq_or_lt with eq|pos
  · rw [← eq]
    simpa using hx
  · have rem := sub_nonneg.mpr hu.2
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1.le rem,mul_lt_mul_of_pos_left hy.1 pos]
    · linarith [mul_le_mul_of_nonneg_left hx.2.le rem,mul_lt_mul_of_pos_left hy.2 pos]

/-- An exact description of every component containing a permutation center.
The converse classification below will exhaust the full component set. -/
theorem component_eq (ρ : Orders B d) (r : ℕ) :
    connectedComponentIn (p.accepted B r) (p.point ρ) = p.inside ρ := by
  apply Set.Subset.antisymm (p.component_inside ρ r)
  intro Y hy
  let line := fun (u : ℝ) (g : Fin B) (i : Fin d) => (1-u)*p.point ρ g i + u*Y g i
  have cont : Continuous line := by
    apply continuous_pi
    intro g
    apply continuous_pi
    intro i
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have start : line 0 = p.point ρ := by funext g i; simp [line]
  have finish : line 1 = Y := by funext g i; simp [line]
  have incl : line '' Set.Icc 0 1 ⊆ p.inside ρ := by
    rintro _ ⟨u,hu,rfl⟩ g i
    exact between hu (p.inside_point ρ g i) (hy g i)
  exact (isPreconnected_Icc.image line cont.continuousOn).subset_connectedComponentIn
    ⟨0,⟨le_rfl,zero_le_one⟩,start⟩ (incl.trans (p.inside_accepted ρ r))
    ⟨1,⟨zero_le_one,le_rfl⟩,finish⟩

theorem components_injective (B r : ℕ) :
    Function.Injective (fun ρ : Orders B d =>
      connectedComponentIn (p.accepted B r) (p.point ρ)) := by
  intro ρ τ h
  dsimp only at h
  rw [p.component_eq,p.component_eq] at h
  exact p.unique_box (p.inside_subset ρ (p.inside_point ρ))
    (p.inside_subset τ (h ▸ p.inside_point ρ))

/-- A finite family of (d!)^B distinct components for a single optimal
terminal value test. No finiteness premise on the full component set. -/
theorem factorial_components (B r : ℕ) :
    ∃ C : Set (Set (Product B d)), C.Finite ∧ C.ncard = d.factorial ^ B ∧
      ∀ U ∈ C, ∃ Y ∈ p.accepted B r, U = connectedComponentIn (p.accepted B r) Y := by
  let f := fun ρ : Orders B d => connectedComponentIn (p.accepted B r) (p.point ρ)
  refine ⟨Set.range f,Set.finite_range _,?_,?_⟩
  · rw [Set.ncard_range_of_injective (show Function.Injective f from
        p.components_injective B r),Nat.card_eq_fintype_card,
      Fintype.card_fun,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  · rintro _ ⟨ρ,rfl⟩
    exact ⟨p.point ρ,p.point_accepted ρ r,rfl⟩

/-! Converse away from faces. A violation in sorted order forces a cut at
the *last* rank violating its lower threshold. Later variables must clear
the next threshold, so no unmarked left vertex can be too close to the cut.
We also use reflected order for upper violations. -/

def Ordered (π : Rank d) (x : Point d) := ∀ i j, π i ≤ π j → x i ≤ x j

/-- A finite exchange argument, permitting ties, used only in the proof.
No sorting step is needed to construct the terminal query. -/
theorem sorting (x : Point d) : ∃ π : Rank d, Ordered π x := by
  let pay (τ : Rank d) (k : Fin d) := ((τ k).val:ℝ)*x k
  obtain ⟨τ,_,best⟩ := exists_max_image (univ : Finset (Rank d)) (fun τ => ∑ k, pay τ k)
    ⟨Equiv.refl _,mem_univ _⟩
  refine ⟨τ,?_⟩
  intro i j le
  by_contra! bad
  have ne : j ≠ i := fun h => bad.ne (congrArg x h)
  have lt : τ i < τ j := le.lt_of_ne (fun h => ne (τ.injective h.symm))
  let S := (univ.erase i).erase j
  let υ := (Equiv.swap i j).trans τ
  have eq (φ : Rank d) : (∑ k, pay φ k) = pay φ i + (pay φ j + ∑ k ∈ S, pay φ k) := by
    rw [← add_sum_erase univ (pay φ) (mem_univ i),
      ← add_sum_erase (univ.erase i) (pay φ) (mem_erase_of_ne_of_mem ne (mem_univ j))]
  have rest : (∑ k ∈ S, pay υ k) = ∑ k ∈ S, pay τ k := by
    refine sum_congr rfl ?_
    intro k hk
    obtain ⟨nj,hi⟩ := mem_erase.mp hk
    have ni := (mem_erase.mp hi).1
    simp only [pay,υ,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ni nj]
  have b := best υ (mem_univ _)
  rw [eq,eq,rest] at b
  have c : ((τ i).val:ℝ) < (τ j).val := Nat.cast_lt.mpr lt
  have pos := mul_pos (sub_pos.mpr c) (sub_pos.mpr bad)
  simp only [pay,υ,Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at b
  linarith

theorem ordered_reflect (ord : Ordered π x) : Ordered (rev π) (p.reflect x) := by
  intro i j a
  simp only [rev,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_le_rev] at a
  exact sub_le_sub_left (ord j i a) _

theorem cut_of_violation (ord : Ordered π x) (bad : ∃ i, x i ≤ p.low (π i)) :
    ∃ k, p.Cut π x k := by
  let S := univ.filter (fun i => x i ≤ p.low (π i))
  obtain ⟨i,hi⟩ := bad
  have ne : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨k,hk,maxrank⟩ := exists_max_image S π ne
  refine ⟨k,fun j le => (ord j k le).trans (mem_filter.mp hk).2,?_⟩
  intro j lt
  have clear : p.low (π j) < x j := lt_of_not_ge
    (fun a => lt.not_ge (maxrank j (mem_filter.mpr ⟨mem_univ _,a⟩)))
  unfold low at clear ⊢
  linarith [p.apart lt,p.small,p.hs]

theorem near_ordered (frame : p.Entire X)
    (nearby : p.nominal r X - p.value r X < p.threshold B r+1)
    (k : Key B) (ord : Ordered π (p.side X k)) : ∀ i, p.low (π i) < p.side X k i := by
  by_contra! h
  obtain ⟨i,cut⟩ := p.cut_of_violation ord h
  obtain ⟨z,hz,gain⟩ := p.amplify frame k cut r
  have bound := (p.minimum frame r).2 (show p.cost r X z ∈ p.costs r X from ⟨z,hz,rfl⟩)
  linarith

theorem near_inside (frame : p.Entire X)
    (nearby : p.nominal r X - p.value r X < p.threshold B r+1) :
    ∃ ρ : Orders B d, X ∈ p.inside ρ := by
  let ρ := fun g => (sorting (X g)).choose
  have ord (g : Fin B) : Ordered (ρ g) (X g) := (sorting (X g)).choose_spec
  refine ⟨ρ,?_⟩
  intro g i
  refine ⟨p.near_ordered frame nearby (g,false) (ord g) i,?_⟩
  have h := p.near_ordered frame nearby (g,true) (p.ordered_reflect (ord g)) i
  change p.low (rev (ρ g) i) < p.reflect (X g) i at h
  simp only [low,rev,Equiv.trans_apply,p.reversed,reflect] at h
  linarith

theorem accepted_iff (r : ℕ) (X : Product B d) :
    X ∈ p.accepted B r ↔ ∃ ρ : Orders B d, X ∈ p.inside ρ := by
  constructor
  · intro test
    exact p.near_inside (r:=r) test.1 (by linarith [test.2])
  · rintro ⟨ρ,h⟩
    exact p.inside_accepted ρ r h

/-- The unit gap applies everywhere outside the union but within the frame,
including ties between arbitrary coordinates and all boundary points. -/
theorem outside_gap (frame : p.Entire X) (outside : ∀ ρ, X ∉ p.inside ρ) (r : ℕ) :
    p.threshold B r+1 ≤ p.nominal r X - p.value r X := by
  apply le_of_not_gt
  intro nearby
  obtain ⟨ρ,h⟩ := p.near_inside frame nearby
  exact outside ρ h

def components (B r : ℕ) : Set (Set (Product B d)) :=
  {U | ∃ X ∈ p.accepted B r, U = connectedComponentIn (p.accepted B r) X}

theorem all_components (B r : ℕ) :
    p.components B r = Set.range (fun ρ : Orders B d =>
      connectedComponentIn (p.accepted B r) (p.point ρ)) := by
  ext U
  constructor
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨ρ,hρ⟩ := (p.accepted_iff r Y).mp hy
    exact ⟨ρ,connectedComponentIn_eq (by rw [p.component_eq]; exact hρ)⟩
  · rintro ⟨ρ,rfl⟩
    exact ⟨_,p.point_accepted ρ r,rfl⟩

/-- Exactly (d!)^B connected components of the accepted set. -/
theorem exact_count (B r : ℕ) :
    (p.components B r).Finite ∧ (p.components B r).ncard = d.factorial ^ B := by
  rw [p.all_components]
  refine ⟨Set.finite_range _,?_⟩
  rw [Set.ncard_range_of_injective (p.components_injective B r),
    Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_perm,
    Fintype.card_fin,Fintype.card_fin]

end Data

/-! Paper parameters. All real quantities are fixed on one input class.
The floor operations here specify the constants used in the reduction. -/

def dim (n : ℕ) (H q : ℝ) := min (n/16) ⌊H/(8*(q-H))⌋₊
def copies (n d : ℕ) := n/(8*d+4)
def spare (n d : ℕ) := n%(8*d+4)

theorem horizon_eq (n d : ℕ) : horizon d (copies n d) (spare n d) = n := by
  unfold horizon copies spare
  have h := Nat.mod_add_div n (8*d+4)
  linarith

theorem copies_size {n d : ℕ} (hd : 2 ≤ d) (hn : d ≤ n/16) :
    1 ≤ copies n d ∧ 8*(copies n d*d) ≤ n ∧ n < 20*(copies n d*d) := by
  have pos : 0 < copies n d := Nat.div_pos (by omega) (by omega)
  have eq := horizon_eq n d
  unfold horizon at eq
  have rem : spare n d < 8*d+4 := Nat.mod_lt _ (by omega)
  refine ⟨pos,?_,?_⟩
  · nlinarith
  · have scale := Nat.mul_le_mul_left (copies n d) hd
    have many := Nat.mul_le_mul_left d pos
    nlinarith

theorem dim_width {n : ℕ} {H q : ℝ} (hh : 0 < H) (gap : H < q)
    (hd : 2 ≤ dim n H q) : (4*(dim n H q:ℝ)+3)*(q-H) < H := by
  have delta := sub_pos.mpr gap
  have eight : (0:ℝ) < 8*(q-H) := by linarith
  have h : (dim n H q:ℝ) ≤ H/(8*(q-H)) := by
    have a : dim n H q ≤ ⌊H/(8*(q-H))⌋₊ := min_le_right _ _
    exact (Nat.cast_le.mpr a).trans (Nat.floor_le (div_nonneg hh.le eight.le))
  have large : (2:ℝ) ≤ (dim n H q:ℝ) := by exact_mod_cast hd
  have sep : 4*(dim n H q:ℝ)+3 < 8*(dim n H q:ℝ) := by linarith
  linarith [mul_lt_mul_of_pos_right sep delta,(le_div_iff₀ eight).mp h]

def chosen {n : ℕ} {H q : ℝ} (hh : 0 < H) (gap : H < q) (hd : 2 ≤ dim n H q) :
    Data (dim n H q) where
  q := q
  H := H
  σ := q-H
  hd := by omega
  hs := sub_pos.mpr gap
  gap := gap
  small := le_rfl
  width := dim_width hh gap hd

/-- Real input frame in dimension B*d, one connected horizon of exactly
n rows, and the exact component count for the paper's choice of constants. -/
theorem chosen_count {n : ℕ} {H q : ℝ} (hh : 0 < H) (gap : H < q)
    (hd : 2 ≤ dim n H q) :
    let d := dim n H q
    let B := copies n d
    let r := spare n d
    let p := chosen hh gap hd
    Fintype.card (Period d B r) = n ∧ 1 ≤ B ∧ 8*(B*d) ≤ n ∧ n < 20*(B*d) ∧
      (p.components B r).Finite ∧ (p.components B r).ncard = d.factorial ^ B := by
  dsimp only
  obtain ⟨pos,upper,lower⟩ := copies_size (n:=n) hd (min_le_left _ _)
  rw [num_periods,horizon_eq]
  exact ⟨rfl,pos,upper,lower,(chosen hh gap hd).exact_count _ _⟩

/-! Serial interpretation of the constructed horizon. Within each group,
the original block precedes its reflected copy, each with two helpers.
These are actual consecutive periods and use a single time axis. -/

def orderKey (a : Key B) := 2*a.1.val + a.2.toNat

def localTime : Local d → ℕ
  | .inl b => b.toNat
  | .inr j => 2+j.val

def number : Period d B r → ℕ
  | .inl (a,i) => orderKey a*(4*d+2) + localTime i
  | .inr j => 2*B*(4*d+2)+j.val

theorem order_bound (a : Key B) : orderKey a < 2*B := by
  rcases a with ⟨g,b⟩
  cases b <;> simp [orderKey]
  omega

theorem order_inj : Function.Injective (orderKey (B:=B)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [orderKey] <;> omega

theorem local_bound (i : Local d) : localTime i < 4*d+2 := by
  rcases i with b|j
  · cases b <;> simp [localTime]
  · simp only [localTime]
    omega

theorem local_inj : Function.Injective (localTime (d:=d)) := by
  rintro (a|i) (b|j)
  · cases a <;> cases b <;> simp [localTime]
  · cases a <;> simp [localTime] <;> omega
  · cases b <;> simp [localTime]
    omega
  · simp [localTime,Fin.ext_iff]

private theorem earlier {g k : ℕ} (h : g < k) (i : Local d) :
    g*(4*d+2) + localTime i < k*(4*d+2) := by
  have u := Nat.mul_le_mul_right (4*d+2) (show g+1 ≤ k from h)
  rw [Nat.add_mul,one_mul] at u
  exact lt_of_lt_of_le (Nat.add_lt_add_left (local_bound i) _) u

theorem number_bound (i : Period d B r) : number i < horizon d B r := by
  rcases i with ⟨a,i⟩|j
  · exact (earlier (order_bound a) i).trans_le (Nat.le_add_right _ _)
  · exact Nat.add_lt_add_left j.isLt _

theorem number_inj : Function.Injective (number (d:=d) (B:=B) (r:=r)) := by
  rintro (⟨a,i⟩|i) (⟨b,j⟩|j) e
  · simp only [number] at e
    rcases lt_trichotomy (orderKey a) (orderKey b) with h|h|h
    · have := earlier h i
      omega
    · have same := order_inj h
      subst b
      rw [local_inj (Nat.add_left_cancel e)]
    · have := earlier h j
      omega
  · simp only [number] at e
    have := earlier (order_bound a) i
    omega
  · simp only [number] at e
    have := earlier (order_bound b) j
    omega
  · simp only [number] at e
    rw [Fin.ext (Nat.add_left_cancel e)]

def clock (d B r : ℕ) : Period d B r ≃ Fin (horizon d B r) :=
  Equiv.ofBijective (fun i => ⟨number i,number_bound i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => number_inj (congrArg Fin.val e),by rw [num_periods,Fintype.card_fin]⟩)

def hour (d : ℕ) : Site B → ℕ
  | .origin => 0
  | .half a => orderKey a*(4*d+2)+1
  | .main a t => orderKey a*(4*d+2)+2+t
  | .tail t => 2*B*(4*d+2)+t

theorem hour_boundary (d : ℕ) (h : t ≤ B) :
    hour d (boundary d B t) = 2*t*(4*d+2) := by
  cases t with
  | zero => simp [hour]
  | succ i =>
    rw [boundary_succ d (⟨i,h⟩ : Fin B)]
    simp [hour,orderKey]
    ring

theorem hour_tail (d B r : ℕ) : hour d (tailAt d B r) = horizon d B r := by
  cases r with
  | zero => simp [tailAt,hour_boundary d (le_refl B),horizon]
  | succ i => simp [tailAt,hour,horizon]

theorem hour_incoming (d : ℕ) (a : Key B) :
    hour d (incoming d a) = orderKey a*(4*d+2) := by
  rcases a with ⟨g,b⟩
  cases b
  · simp [incoming,orderKey,hour_boundary d g.isLt.le]
  · simp [incoming,orderKey,hour]
    ring

namespace Data

variable (p : Data d) {X : Product B d} {s : Path B}

theorem consecutive (r : ℕ) (X : Product B d) (i : Period d B r) :
    hour d (p.row r X i).start = (clock d B r i).val ∧
    hour d (p.row r X i).stop = (clock d B r i).val+1 := by
  change _ = number i ∧ _ = number i+1
  rcases i with ⟨a,(b|j)⟩|j
  · cases b
    · simp only [row,hour_incoming,number,localTime]
      simp [hour]
    · simp [row,hour,number,localTime]
  · simp only [row,hour,number,localTime]
    omega
  · simp only [row,hour_tail,horizon,number]
    simp [Nat.add_assoc]

/-- The stock on the serial time axis, with initial stock s.origin. -/
def linear (r : ℕ) (X : Product B d) (s : Path B) : Stock
  | 0 => s .origin
  | t+1 => if h : t < horizon d B r then
      s (p.row r X ((clock d B r).symm ⟨t,h⟩)).stop else 0

theorem linear_stop (r : ℕ) (X : Product B d) (s : Path B) (i : Period d B r) :
    p.linear r X s (hour d (p.row r X i).stop) = s (p.row r X i).stop := by
  rw [(p.consecutive r X i).2,linear,dif_pos (clock d B r i).isLt]
  simp

theorem linear_main (r : ℕ) (X : Product B d) (s : Path B) (a : Key B)
    (ht : t ≤ 4*d) :
    p.linear r X s (hour d (.main a t)) = s (.main a t) := by
  cases t with
  | zero => exact p.linear_stop r X s (.inl (a,.inl true))
  | succ j => exact p.linear_stop r X s (.inl (a,.inr ⟨j,ht⟩))

theorem linear_boundary (r : ℕ) (X : Product B d) (s : Path B) (ht : t ≤ B) :
    p.linear r X s (hour d (boundary d B t)) = s (boundary d B t) := by
  cases t with
  | zero => rw [boundary_zero]; rfl
  | succ j =>
    rw [boundary_succ d (⟨j,ht⟩ : Fin B)]
    exact p.linear_main r X s _ le_rfl

theorem linear_tail (X : Product B d) (s : Path B) (ht : t ≤ r) :
    p.linear r X s (hour d (tailAt d B t)) = s (tailAt d B t) := by
  cases t with
  | zero =>
    rw [tailAt,if_pos rfl]
    exact p.linear_boundary r X s le_rfl
  | succ j => exact p.linear_stop r X s (.inr ⟨j,ht⟩)

theorem linear_start (r : ℕ) (X : Product B d) (s : Path B) (i : Period d B r) :
    p.linear r X s (hour d (p.row r X i).start) = s (p.row r X i).start := by
  rcases i with ⟨a,(b|j)⟩|j
  · cases b
    · simp only [row,incoming]
      split
      · exact p.linear_main r X s _ le_rfl
      · exact p.linear_boundary r X s a.1.isLt.le
    · exact p.linear_stop r X s (.inl (a,.inl false))
  · exact p.linear_main r X s a j.isLt.le
  · exact p.linear_tail X s j.isLt.le

/-- Serial data indexed from 0 to n-1. A row has only demand and setup fee.
Production and holding rates are both 1. -/
def serial (r : ℕ) (X : Product B d) (t : Fin (horizon d B r)) : ℝ × ℝ :=
  let w := p.row r X ((clock d B r).symm t)
  (w.need,w.fee)

def production (r : ℕ) (X : Product B d) (z : Stock) (t : Fin (horizon d B r)) :=
  (p.serial r X t).1 + z (t.val+1) - z t.val

theorem one_batch {u : ℝ} (h : 0 ≤ u ∧ u ≤ p.q) :
    (⌈u/p.q⌉₊:ℝ) = 1-(shut u:ℝ) := by
  rcases h.1.eq_or_lt with eq|pos
  · rw [← eq]
    simp [shut]
  · have one : ⌈u/p.q⌉₊ = 1 := by
      have up := (Nat.ceil_le (n:=1)).mpr
        (show u/p.q ≤ (↑(1:ℕ):ℝ) by rw [Nat.cast_one]; exact (div_le_one p.qpos).mpr h.2)
      have lo := Nat.ceil_pos.mpr (div_pos pos p.qpos)
      omega
    simp [one,shut,pos.ne']

def bill (r : ℕ) (X : Product B d) (z : Stock) :=
  ∑ t, (p.production r X z t + z (t.val+1) +
    (p.serial r X t).2 * (⌈p.production r X z t / p.q⌉₊:ℝ))

structure SerialOK (r : ℕ) (X : Product B d) (z : Stock) : Prop where
  start : z 0 = 0
  stop : z (horizon d B r) = 0
  stock : ∀ t ≤ horizon d B r, 0 ≤ z t ∧ z t ≤ p.H
  prod : ∀ t, 0 ≤ p.production r X z t ∧ p.production r X z t ≤ p.q

def serialCosts (r : ℕ) (X : Product B d) :=
  {v | ∃ z, p.SerialOK r X z ∧ p.bill r X z = v}

theorem serial_row (r : ℕ) (X : Product B d) (i : Period d B r) :
    p.serial r X (clock d B r i) = ((p.row r X i).need,(p.row r X i).fee) := by
  simp [serial]

theorem serial_inputs (f : p.Entire X) (t : Fin (horizon d B r)) :
    0 < (p.serial r X t).1 ∧ (p.serial r X t).1 < p.q ∧ 0 < (p.serial r X t).2 :=
  p.inputs f ((clock d B r).symm t)

theorem serial_nominal (r : ℕ) (X : Product B d) :
    p.nominal r X = ∑ t, ((p.serial r X t).1+(p.serial r X t).2) := by
  apply Fintype.sum_equiv (clock d B r)
  intro i
  rw [p.serial_row]

def Matches (r : ℕ) (X : Product B d) (s : Path B) (z : Stock) :=
  ∀ i, z (clock d B r i).val = s (p.row r X i).start ∧
    z ((clock d B r i).val+1) = s (p.row r X i).stop

theorem match_linear (r : ℕ) (X : Product B d) (s : Path B) :
    p.Matches r X s (p.linear r X s) := by
  intro i
  have es := p.linear_start r X s i
  have et := p.linear_stop r X s i
  rw [(p.consecutive r X i).1] at es
  rw [(p.consecutive r X i).2] at et
  exact ⟨es,et⟩

theorem match_output {z : Stock} (m : p.Matches r X s z) (i : Period d B r) :
    p.production r X z (clock d B r i) = (p.row r X i).output s := by
  rw [production,p.serial_row,(m i).1,(m i).2]
  rfl

theorem match_cost {z : Stock} (m : p.Matches r X s z) (f : p.SerialOK r X z) :
    p.cost r X s = p.bill r X z := by
  apply Fintype.sum_equiv (clock d B r)
  intro i
  rw [p.one_batch (f.prod (clock d B r i)),p.match_output m,p.serial_row,(m i).2]
  rfl

theorem linear_ok (f : p.Feasible r X s) : p.SerialOK r X (p.linear r X s) := by
  refine ⟨f.start,?_,?_,?_⟩
  · rw [← hour_tail d B r,p.linear_tail X s le_rfl]
    exact f.stop
  · intro i hi
    cases i with
    | zero => exact f.stock .origin
    | succ j =>
      rw [linear,dif_pos (show j < horizon d B r from hi)]
      exact f.stock _
  · intro t
    obtain ⟨i,rfl⟩ := (clock d B r).surjective t
    rw [p.match_output (p.match_linear r X s)]
    exact f.produce i

def readStock (d r : ℕ) (z : Stock) : Path B :=
  fun v => if hour d v ≤ horizon d B r then z (hour d v) else 0

theorem match_read (r : ℕ) (X : Product B d) (z : Stock) :
    p.Matches r X (readStock d r z) z := by
  intro i
  have lt := (clock d B r i).isLt
  unfold readStock
  rw [(p.consecutive r X i).1, (p.consecutive r X i).2,
    if_pos lt.le, if_pos (show (clock d B r i).val + 1 ≤ horizon d B r from lt)]
  exact ⟨rfl,rfl⟩

theorem read_ok {z : Stock} (f : p.SerialOK r X z) : p.Feasible r X (readStock d r z) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [readStock,hour,f.start]
  · simp [readStock,hour_tail,f.stop]
  · intro v
    unfold readStock
    split
    · exact f.stock _ (by assumption)
    · exact ⟨le_rfl,p.hpos.le⟩
  · intro i
    rw [← p.match_output (p.match_read r X z)]
    exact f.prod _

/-- Equality of the full cost sets. Thus no assumption about optimum
attainment or resetting stock is needed to transfer the test. -/
theorem serial_equiv (r : ℕ) (X : Product B d) :
    p.costs r X = p.serialCosts r X := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,p.linear_ok hz,(p.match_cost (p.match_linear _ _ _) (p.linear_ok hz)).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,p.read_ok hz,p.match_cost (p.match_read _ _ _) hz⟩

theorem true_minimum (f : p.Entire X) (r : ℕ) :
    IsLeast (p.serialCosts r X) (p.value r X) := by
  rw [← p.serial_equiv]
  exact p.minimum f r

/-- An arbitrary exact serial optimum oracle yields the same decision set.
The oracle need only be correct inside the closed input frame. -/
theorem serial_test (r : ℕ) (V : Product B d → ℝ)
    (correct : ∀ Y, p.Entire Y → IsLeast (p.serialCosts r Y) (V Y)) :
    {Y | p.Entire Y ∧
      (∑ t, ((p.serial r Y t).1+(p.serial r Y t).2)) - V Y ≤ p.threshold B r}
      = p.accepted B r := by
  ext Y
  change p.Entire Y ∧ _ ↔ p.Entire Y ∧ _
  rw [← p.serial_nominal]
  constructor
  · rintro ⟨f,h⟩
    rw [(correct Y f).unique (p.true_minimum f r)] at h
    exact ⟨f,h⟩
  · rintro ⟨f,h⟩
    rw [← (correct Y f).unique (p.true_minimum f r)] at h
    exact ⟨f,h⟩

theorem oracle_count (r : ℕ) (V : Product B d → ℝ)
    (correct : ∀ Y, p.Entire Y → IsLeast (p.serialCosts r Y) (V Y)) :
    let A := {Y | p.Entire Y ∧
      (∑ t, ((p.serial r Y t).1+(p.serial r Y t).2)) - V Y ≤ p.threshold B r}
    let C := {U | ∃ Y ∈ A, U = connectedComponentIn A Y}
    C.Finite ∧ C.ncard = d.factorial ^ B := by
  dsimp only
  rw [p.serial_test r V correct]
  exact p.exact_count B r

end Data

/-! Explicit finite inequalities used before applying a decision-tree
component bound. These also control the case of bounded d. -/

theorem dim_scale (n : ℕ) {H q : ℝ} (hh : 0 < H) (gap : H < q) :
    8*(dim n H q:ℝ) ≤ min (n:ℝ) (H/(q-H)) ∧
    min (n:ℝ) (H/(q-H)) < 16*((dim n H q:ℝ)+1) := by
  have delta := sub_pos.mpr gap
  have eight : (0:ℝ) < 8*(q-H) := by linarith
  have a : dim n H q ≤ n/16 := min_le_left _ _
  have b : dim n H q ≤ ⌊H/(8*(q-H))⌋₊ := min_le_right _ _
  constructor
  · apply le_min
    · exact_mod_cast (show 8*dim n H q ≤ n by omega)
    · have ub := (Nat.cast_le.mpr b).trans (Nat.floor_le (div_nonneg hh.le eight.le))
      apply (le_div_iff₀ delta).mpr
      linarith [(le_div_iff₀ eight).mp ub]
  · rcases le_total (n/16) ⌊H/(8*(q-H))⌋₊ with le|le
    · rw [dim,min_eq_left le]
      apply lt_of_le_of_lt (min_le_left _ _)
      exact_mod_cast (show n < 16*(n/16+1) by omega)
    · rw [dim,min_eq_right le]
      apply lt_of_le_of_lt (min_le_right _ _)
      apply (div_lt_iff₀ delta).mpr
      have h := (div_lt_iff₀ eight).mp (Nat.lt_floor_add_one (H/(8*(q-H))))
      linarith

private theorem ascending (d : ℕ) : ∏ i : Fin d, (i.val+1) = d.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => i+1) d]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ,Nat.mul_comm]

theorem factorial_growth (d : ℕ) : d^d ≤ d.factorial^2 := by
  have each (i : Fin d) : d ≤ (i.val+1)*((Fin.revPerm i).val+1) := by
    rw [Fin.revPerm_apply,Fin.val_rev]
    have eq : d = (d-(i.val+1))+(i.val+1) := by omega
    nlinarith [Nat.zero_le ((d-(i.val+1))*i.val)]
  have h := prod_le_prod' (s:=univ) (fun i _ => each i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,
    Equiv.prod_comp Fin.revPerm (fun i => i.val+1),ascending] at h
  rw [sq]
  exact h

theorem count_growth (p : Data d) (B r : ℕ) :
    d^(B*d) ≤ (p.components B r).ncard ^ 2 := by
  rw [(p.exact_count B r).2,Nat.mul_comm B d,pow_mul,pow_right_comm d.factorial B 2]
  exact Nat.pow_le_pow_left (factorial_growth d) B

end Charge.Paired

#print axioms Charge.Paired.weight_formula
#print axioms Charge.Paired.Data.segment_iff
#print axioms Charge.Paired.Data.recurrence_iff
#print axioms Charge.Paired.Data.exact_of_reach
#print axioms Charge.Paired.Data.rank_bound
#print axioms Charge.Paired.Data.face_witness
#print axioms Charge.Paired.Data.upper
#print axioms Charge.Paired.Data.improved
#print axioms Charge.Paired.Data.no_boundary
#print axioms Charge.Paired.Data.accepted_iff
#print axioms Charge.Paired.Data.outside_gap
#print axioms Charge.Paired.Data.component_eq
#print axioms Charge.Paired.Data.exact_count
#print axioms Charge.Paired.Data.one_batch
#print axioms Charge.Paired.Data.serial_equiv
#print axioms Charge.Paired.Data.true_minimum
#print axioms Charge.Paired.Data.oracle_count
#print axioms Charge.Paired.chosen_count
#print axioms Charge.Paired.dim_scale
#print axioms Charge.Paired.count_growth
