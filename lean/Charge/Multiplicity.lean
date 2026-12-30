import Charge.Mixed

/-!
Equality test used by the multiplicity lower bound. Input demands vary
continuously. Nothing is assumed about the shape of the stock limits.
All products are scaled by q to avoid dividing the terminal comparison.
-/
set_option autoImplicit false
noncomputable section

namespace Charge.WW.Series

def UnitRates (A : Series) : Prop := ∀ i, A.f i = 1 ∧ A.p i = 1 ∧ A.h i = 1

def total (A : Series) : ℕ → ℝ
  | 0 => 0
  | i+1 => total A i + A.d i

def FullGrid (A : Series) (q : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, ∃ j : ℕ, j ≤ A.m i ∧ A.d i = (j:ℝ)*q

def Fits (A : Series) (q : ℝ) (n : ℕ) : Prop :=
  ∀ i < n, A.d i ≤ (A.m i:ℝ)*q

variable {q b c : ℝ} {L : List ℝ} {n : ℕ} {A : Series}

theorem unit_bill (rates : A.UnitRates) (q v b : ℝ) (i : ℕ) :
    A.amountDue q i v b = (loss q 0 v:ℝ) + v + b := by
  simp [amountDue,(rates i).1,(rates i).2.1,(rates i).2.2]

theorem Plan.bill_lower (p : A.Plan q n b L c) (rates : A.UnitRates) (hq : 0 < q) :
    (q+1)*(A.total n+b) ≤ q*c := by
  induction p with
  | nil => simp [total]
  | @step i b b' v c L h flow _ _ hs _ ih =>
    rw [total,unit_bill rates]
    have hv := reached hq 0 v
    linarith [congrArg ((q+1)*·) flow, mul_nonneg hq.le hs]

theorem Plan.equality (p : A.Plan q n b L c) (rates : A.UnitRates) (hq : 0 < q)
    (eq : (q+1)*(A.total n+b) = q*c) : b = 0 ∧ A.FullGrid q n := by
  induction p with
  | nil => exact ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @step i b b' v c L h flow _ cap hs _ ih =>
    rw [total,unit_bill rates] at eq
    have hb := h.bill_lower rates hq
    have hv := reached hq 0 v
    have hy := congrArg ((q+1)*·) flow
    have hz := mul_nonneg hq.le hs
    have hz' : q*b' = 0 := by linarith
    have z : b' = 0 := (mul_eq_zero.mp hz').resolve_left hq.ne'
    obtain ⟨prev,past⟩ := ih (by linarith)
    refine ⟨z,?_⟩
    intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht|ht
    · exact past _ ht
    subst t
    have whole : v = (loss q 0 v:ℝ)*q := by linarith
    exact ⟨loss q 0 v, (loss_le hq _ _ _).mpr (by linarith), by linarith⟩


theorem Fits.live (hf : A.Fits q n) : A.live q n := by
  intro i hi
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [reach]
    exact le_min (A.bound _) (by linarith [ih (Nat.le_of_succ_le hi),hf i hi])

theorem FullGrid.attains (grid : A.FullGrid q n) (rates : A.UnitRates) (hq : 0 < q) :
    ∃ L c, A.Plan q n 0 L c ∧ (q+1)*A.total n = q*c := by
  induction n with
  | zero => exact ⟨[],0,Plan.nil, by simp [total]⟩
  | succ i ih =>
    obtain ⟨L,c,h,eq⟩ := ih (fun t ht => grid t (Nat.lt_succ_of_lt ht))
    obtain ⟨j,bound,whole⟩ := grid i (Nat.lt_succ_self i)
    have hj : (j:ℝ)*q ≤ (A.m i:ℝ)*q :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) hq.le
    have hc : loss q 0 (A.d i) ≤ j := (loss_le hq _ _ _).mpr (by linarith)
    have hl : (loss q 0 (A.d i):ℝ)*q = A.d i := by
      linarith [reached hq 0 (A.d i),mul_le_mul_of_nonneg_right
        (Nat.cast_le (α := ℝ) |>.mpr hc) hq.le]
    refine ⟨A.d i::L, c + A.amountDue q i (A.d i) 0,
      Plan.step h (by ring) (A.demand i) (by linarith) le_rfl (A.bound i),?_⟩
    rw [total,unit_bill rates]
    linarith

/-- Every real demand in its own production range is feasible. With all
    three charges one, the value test selects exactly the full grid. -/
theorem multiplicity_test (rates : A.UnitRates) (hq : 0 < q) (fit : A.Fits q n) :
    (q+1)*A.total n ≤ q*(A.state q n).base ∧
    ((q+1)*A.total n = q*(A.state q n).base ↔ A.FullGrid q n) := by
  obtain ⟨plan,best⟩ := optimized hq fit.live n le_rfl
  have low := plan.bill_lower rates hq
  rw [add_zero] at low
  refine ⟨low,?_,?_⟩
  · intro he
    exact (plan.equality rates hq (by rwa [add_zero])).2
  · intro grid
    obtain ⟨L,c,w,he⟩ := grid.attains rates hq
    exact le_antisymm low (he.symm ▸ mul_le_mul_of_nonneg_left (best L c w) hq.le)

end Charge.WW.Series
