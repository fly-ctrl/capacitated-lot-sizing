import Charge.Multiplicity
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-! An explicit family of M^n different components for a single
terminal optimum, with arbitrary prescribed stock bounds. -/

set_option autoImplicit false
noncomputable section
namespace Charge.WW.Grid

variable {n M : ℕ} {q : ℝ} {x : Fin n → ℝ} {H : ℕ → ℝ}

def data (M : ℕ) (H : ℕ → ℝ) (x : Fin n → ℝ) : Series where
  d i := if hi : i < n then max 0 (x ⟨i,hi⟩) else 0
  H i := max 0 (H i)
  f _ := 1
  p _ := 1
  h _ := 1
  m _ := M
  demand i := by split <;> simp
  bound _ := le_max_left _ _
  fee _ := zero_le_one
  ww _ := by norm_num

def Frame (M : ℕ) (q : ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i, 0 < x i ∧ x i ≤ (M:ℝ)*q

def accepted (n M : ℕ) (q : ℝ) (H : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x | Frame M q x ∧ (q+1)*(data M H x).total n = q*((data M H x).state q n).base}

def point (q : ℝ) (w : Fin n → Fin M) (i : Fin n) : ℝ :=
  ((w i).val + 1 : ℕ)*q

theorem entry (h : Frame M q x) (i : Fin n) : (data M H x).d i.val = x i := by
  simp [data,i.isLt,max_eq_right (h i).1.le]

theorem test (hq : 0 < q) (h : Frame M q x) :
    x ∈ accepted n M q H ↔ (data M H x).FullGrid q n := by
  have cost : (data M H x).UnitRates := fun _ => ⟨rfl,rfl,rfl⟩
  have fit : (data M H x).Fits q n := by
    intro i hi
    rw [entry (H := H) h (⟨i,hi⟩ : Fin n)]
    exact (h ⟨i,hi⟩).2
  exact ⟨fun a => (Series.multiplicity_test cost hq fit).2.mp a.2,
    fun a => ⟨h, (Series.multiplicity_test cost hq fit).2.mpr a⟩⟩

theorem point_in (hq : 0 < q) (w : Fin n → Fin M) :
    point q w ∈ accepted n M q H := by
  have h : Frame M q (point q w) := by
    intro i
    constructor
    · exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hq
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (w i).isLt) hq.le
  apply (test hq h).mpr
  intro i hi
  rw [entry (H := H) h (⟨i,hi⟩ : Fin n)]
  exact ⟨(w ⟨i,hi⟩).val + 1, (w ⟨i,hi⟩).isLt,rfl⟩

theorem injective (hq : 0 < q) :
    Function.Injective (point (n := n) (M := M) q) := by
  intro w v he
  funext i
  have hh := congrFun he i
  unfold point at hh
  have h := mul_right_cancel₀ hq.ne' hh
  exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℝ) h))


theorem exactly (hq : 0 < q) (H : ℕ → ℝ) :
    accepted n M q H = Set.range (point (M := M) (n := n) q) := by
  classical
  ext x
  constructor
  · intro hx
    have hf := (test (H := H) hq hx.1).mp hx
    have each : ∀ i : Fin n, ∃ j : Fin M, x i = (j.val+1:ℕ)*q := by
      intro i
      obtain ⟨j,hj,eq⟩ := hf i i.isLt
      rw [entry hx.1] at eq
      cases j with
      | zero =>
        simp at eq
        exact ((hx.1 i).1.ne' eq).elim
      | succ j => exact ⟨⟨j,hj⟩,eq⟩
    exact ⟨fun i => (each i).choose, funext fun i => (each i).choose_spec.symm⟩
  · rintro ⟨w,rfl⟩
    exact point_in hq w

theorem component (hq : 0 < q) (hx : x ∈ accepted n M q H) :
    connectedComponentIn (accepted n M q H) x = {x} := by
  classical
  let S := accepted n M q H
  have hf : S.Finite := by rw [show S = _ from exactly hq H]; exact Set.finite_range _
  let U := (S \ {x})ᶜ
  let V := ({x} : Set (Fin n → ℝ))ᶜ
  have hu : IsOpen U := (hf.sdiff.isClosed).isOpen_compl
  have hv : IsOpen V := isClosed_singleton.isOpen_compl
  have px := mem_connectedComponentIn hx
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr px)
  intro y hy
  by_contra bad
  have cov : connectedComponentIn S x ⊆ U ∪ V := by
    intro z _
    by_cases h : z = x
    · exact Or.inl (fun hb => hb.2 h)
    exact Or.inr h
  obtain ⟨z,hz,h₁,h₂⟩ := isPreconnected_connectedComponentIn U V hu hv cov
    ⟨x,px,fun hb => hb.2 rfl⟩ ⟨y,hy,bad⟩
  exact h₁ ⟨connectedComponentIn_subset _ _ hz,h₂⟩

theorem count (hq : 0 < q) (H : ℕ → ℝ) :
    (accepted n M q H).Finite ∧ (accepted n M q H).ncard = M^n ∧
    ∀ x ∈ accepted n M q H, connectedComponentIn (accepted n M q H) x = {x} := by
  refine ⟨?_,?_,fun _ hx => component hq hx⟩
  · rw [exactly hq H]
    exact Set.finite_range _
  · rw [exactly hq H,Set.ncard_range_of_injective (injective hq),
      Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]

end Charge.WW.Grid
