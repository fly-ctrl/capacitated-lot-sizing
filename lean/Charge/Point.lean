import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
One label contributes its credit less a nonnegative integral loss.
The history field is ghost data, used only to justify interval prices.
-/
set_option autoImplicit false
noncomputable section
namespace Charge

structure Row where
  r : ℝ
  d : ℝ
  w : ℝ

abbrev Input := ℕ → Row

structure Valid (A : Input) (n : ℕ) : Prop where
  order : ∀ i j, i ≤ j → j < n → (A i).r ≤ (A j).r
  fits : ∀ i, i < n → (A i).r ≤ (A i).d
  nn : ∀ i, i < n → 0 ≤ (A i).w

theorem Valid.shorten {A : Input} {m n : ℕ} (g : Valid A n) (h : m ≤ n) :
    Valid A m :=
  ⟨fun i j hij hj => g.order i j hij (hj.trans_le h),
    fun i hi => g.fits i (hi.trans_le h), fun i hi => g.nn i (hi.trans_le h)⟩

structure Site where
  y : ℝ
  k : ℝ
  a : ℕ
  c : Option ℕ
  tail : List ℕ

def seed (i : ℕ) (r : ℝ) : Site := ⟨r,0,i,none,[]⟩
def lift (q : ℝ) (i : ℕ) (p : Site) : Site :=
  {p with y := p.y+q, k := p.k+1, tail := i::p.tail}
def loss (q x y : ℝ) : ℕ := ⌈(y-x)/q⌉₊
def clip (q d : ℝ) (i : ℕ) (p : Site) : Site :=
  if p.y ≤ d then p
  else
    let h : ℝ := loss q d p.y
    ⟨p.y-h*q,p.k-h,p.a,some i,[]⟩
def pay (q x : ℝ) (p : Site) : ℝ := p.k - loss q x p.y

variable {q x y d : ℝ}

theorem loss_le (hq : 0 < q) (x y : ℝ) (m : ℕ) :
    loss q x y ≤ m ↔ y ≤ x + m*q := by
  rw [loss, Nat.ceil_le, div_le_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem loss_zero (hq : 0 < q) (x y : ℝ) :
    loss q x y = 0 ↔ y ≤ x := by
  rw [← Nat.le_zero, loss_le hq]
  simp

theorem reached (hq : 0 < q) (x y : ℝ) :
    y ≤ x + (loss q x y : ℝ)*q :=
  (loss_le hq x y _).mp le_rfl

theorem just_short (hq : 0 < q) (hy : d < y) :
    d < y - (loss q d y : ℝ)*q + q := by
  have hn : loss q d y ≠ 0 := mt (loss_zero hq d y).mp (not_le.mpr hy)
  cases he : loss q d y with
  | zero => contradiction
  | succ m =>
    have h : ¬loss q d y ≤ m := by omega
    rw [loss_le hq] at h
    push_cast
    linarith

theorem loss_mono (hq : 0 < q) {s t : ℝ} (st : s ≤ t) (y : ℝ) :
    loss q t y ≤ loss q s y := by
  rw [loss_le hq]
  linarith [reached hq s y]

theorem loss_advance (hq : 0 < q) (x y : ℝ) :
    loss q x (y+q) = loss q (x-q) y := by
  apply Nat.le_antisymm
  · rw [loss_le hq]
    linarith [reached hq (x-q) y]
  · rw [loss_le hq]
    linarith [reached hq x (y+q)]

theorem loss_succ (hq : 0 < q) (h : x < y+q) :
    loss q x (y+q) = loss q x y + 1 := by
  apply Nat.le_antisymm
  · rw [loss_le hq]
    push_cast
    linarith [reached hq x y]
  · have hn : loss q x (y+q) ≠ 0 := mt (loss_zero hq _ _).mp (not_le.mpr h)
    cases he : loss q x (y+q) with
    | zero => contradiction
    | succ m =>
      rw [Nat.succ_le_succ_iff, loss_le hq]
      have a := reached hq x (y+q)
      rw [he] at a
      push_cast at a
      linarith

theorem fold_loss (hq : 0 < q) (x d y : ℝ) :
    loss q (min x d) y = loss q d y + loss q x (y-(loss q d y : ℝ)*q) := by
  have r := reached hq d y
  rcases le_total d x with h|h
  · rw [min_eq_right h, (loss_zero hq x _).mpr (by linarith), Nat.add_zero]
  rw [min_eq_left h]
  apply Nat.le_antisymm
  · rw [loss_le hq]
    push_cast
    linarith [reached hq x (y-(loss q d y : ℝ)*q)]
  · have hle := loss_mono hq h y
    rw [Nat.add_comm, ← Nat.le_sub_iff_add_le hle, loss_le hq, Nat.cast_sub hle]
    linarith [reached hq x y]


theorem clip_le (hq : 0 < q) (d : ℝ) (i : ℕ) (p : Site) :
    (clip q d i p).y ≤ d := by
  unfold clip
  split
  · assumption
  · dsimp only
    linarith [reached hq d p.y]

theorem pay_clip (hq : 0 < q) (d x : ℝ) (i : ℕ) (p : Site) :
    pay q x (clip q d i p) = pay q (min x d) p := by
  unfold pay clip
  rw [fold_loss hq]
  split
  · rename_i h
    rw [(loss_zero hq _ _).mpr h]
    simp
  · dsimp only
    push_cast
    ring

theorem pay_seed (hq : 0 < q) {r : ℝ} (h : r ≤ x) (i : ℕ) :
    pay q x (seed i r) = 0 := by
  simp [pay,seed,(loss_zero hq _ _).mpr h]

theorem pay_lift (hq : 0 < q) (x : ℝ) (i : ℕ) (p : Site) :
    pay q x (lift q i p) = pay q (x-q) p + 1 := by
  simp only [pay,lift,loss_advance hq]
  ring

theorem pay_late (hq : 0 < q) (i : ℕ) {p : Site} (h : x < p.y+q) :
    pay q x (lift q i p) = pay q x p := by
  simp only [pay,lift,loss_succ hq h]
  push_cast
  ring

theorem pay_early (hq : 0 < q) {p : Site} (h : p.y+q ≤ x) :
    pay q x p = pay q (x-q) p := by
  unfold pay
  rw [(loss_zero hq x p.y).mpr (by linarith), (loss_zero hq (x-q) p.y).mpr (by linarith)]

theorem pay_mono (hq : 0 < q) {s t : ℝ} (st : s ≤ t) (p : Site) :
    pay q s p ≤ pay q t p := by
  unfold pay
  exact sub_le_sub_left (Nat.cast_le.mpr (loss_mono hq st _)) _

theorem pay_lift_ge (hq : 0 < q) (x : ℝ) (i : ℕ) (p : Site) :
    pay q x p ≤ pay q x (lift q i p) := by
  rcases lt_or_ge x (p.y+q) with h|h
  · exact le_of_eq (pay_late hq _ h).symm
  rw [pay_lift hq,pay_early hq h]
  linarith

end Charge
