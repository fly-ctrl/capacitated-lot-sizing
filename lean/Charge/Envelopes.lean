import Charge.FiniteRun

/-!
Cumulative production windows with a reference stock for linear billing.
Feasibility of whole plans is preserved, including their actual batch
counts. The empty endpoint means production exactly at the running lower
envelope. This does not price positive and negative stock separately.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

structure Window where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  ref : ℕ → ℝ

namespace Window

def floorLine (W : Window) : ℕ → ℝ
  | 0 => 0
  | i+1 => max (W.floorLine i) (W.lo i)

def describes (W : Window) (A : Series) :=
  ∀ i, A.d i = W.floorLine (i+1) - W.floorLine i ∧
       A.H i = W.hi i - W.floorLine (i+1)

def correction (W : Window) (A : Series) : ℕ → ℝ
  | 0 => 0
  | i+1 => W.correction A i + A.h i * (W.floorLine (i+1)-W.ref i)

inductive Feasible (W : Window) (A : Series) (q : ℝ) : ℕ → ℝ → List ℝ → ℝ → Prop
  | nil : W.Feasible A q 0 0 [] 0
  | step {i X Y v L c} : W.Feasible A q i X L c →
      X+v=Y → 0 ≤ v → v ≤ A.m i*q → W.lo i ≤ Y → Y ≤ W.hi i →
      W.Feasible A q (i+1) Y (v::L) (c+A.amountDue q i v (Y-W.ref i))

variable {W : Window} {A : Series} {q X v c : ℝ} {i n : ℕ} {L : List ℝ}

theorem Feasible.lower (h : W.Feasible A q n X L c) : W.floorLine n ≤ X := by
  induction h with
  | nil => exact le_rfl
  | step _ h1 h2 _ h3 _ ih =>
    rw [floorLine]
    exact max_le (by linarith) h3

theorem reject (e : W.hi i < W.floorLine (i+1)) : ¬W.Feasible A q (i+1) X L c := by
  intro h
  have g := h.lower
  cases h with
  | step _ _ _ _ _ u => exact e.not_ge (g.trans u)

theorem Feasible.convert (h : W.Feasible A q n X L c) (e : W.describes A) :
    A.Plan q n (X-W.floorLine n) L (c-W.correction A n) := by
  induction h with
  | nil => simpa [floorLine,correction] using (Series.Plan.nil (A:=A) (q:=q))
  | @step j x y u M cost g bal lo hi wd wu ih =>
    have a := (e j).1
    have b := (e j).2
    have r := (Feasible.step g bal lo hi wd wu).lower
    have idn : cost+A.amountDue q j u (y-W.ref j)-W.correction A (j+1) =
        cost-W.correction A j+A.amountDue q j u (y-W.floorLine (j+1)) := by
      rw [correction,Series.amountDue,Series.amountDue]
      ring
    rw [idn]
    exact Series.Plan.step ih (by linarith) lo hi (sub_nonneg.mpr r) (by linarith)

theorem build (e : W.describes A) (h : A.Plan q n X L c) :
    W.Feasible A q n (X+W.floorLine n) L (c+W.correction A n) := by
  induction h with
  | nil => simpa [floorLine,correction] using (Feasible.nil (W:=W) (A:=A) (q:=q))
  | @step j x y u cost M _ bal lo hi wd wu ih =>
    have a := (e j).1
    have b := (e j).2
    have r : W.lo j ≤ W.floorLine (j+1) := le_max_right _ _
    have idn : cost+A.amountDue q j u y+W.correction A (j+1) =
        cost+W.correction A j+A.amountDue q j u (y+W.floorLine (j+1)-W.ref j) := by
      rw [correction,Series.amountDue,Series.amountDue]
      ring
    rw [idn]
    exact Feasible.step ih (by linarith) lo hi (by linarith) (by linarith)

theorem iff_plan (e : W.describes A) : W.Feasible A q n X L c ↔
    A.Plan q n (X-W.floorLine n) L (c-W.correction A n) := by
  exact ⟨fun h => h.convert e,fun h => by simpa using build e h⟩

theorem optimal (e : W.describes A) (hq : 0 < q) (h : A.live q n) (hi : i ≤ n) :
    let s := Finite.run A q i
    let xs := Stream.unwind q s.trace 0
    let cost := s.base + W.correction A i
    W.Feasible A q i (W.floorLine i) xs cost ∧
      ∀ Y k, W.Feasible A q i (W.floorLine i) Y k → cost ≤ k := by
  have h1 := Finite.optimal hq h hi
  refine ⟨by simpa using build e h1.1,?_⟩
  intro Y k hk
  have t := hk.convert e
  rw [sub_self] at t
  exact le_sub_iff_add_le.mp (h1.2 _ _ t)

/-- The pre-demand cap form has exactly the same feasible stock interval. -/
theorem cap {b d s u r : ℝ} (balance : r+u=d+s) :
    (0 ≤ s ∧ r+u ≤ b) ↔ (0 ≤ s ∧ s ≤ b-d) := by
  rw [balance]
  constructor <;> intro h <;> exact ⟨h.1,by linarith [h.2]⟩

end Window
end Charge.WW
