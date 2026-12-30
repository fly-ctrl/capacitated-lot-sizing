import Charge.Cover

/-!
Arbitrary real net replenishments and variable capacities. Cap after adding
the signed supply, then make at most one optional payment. Even a skipped
event must leave nonnegative stock. No future supplies enter the prefix.
-/
set_option autoImplicit false
noncomputable section
namespace Charge

structure Warehouse where
  init : ℝ
  cap : ℕ → ℝ
  net : ℕ → ℝ
  gain : ℕ → ℝ
  init_nonneg : 0 ≤ init
  cap_nonneg : ∀ i, 0 ≤ cap i
  gain_nonneg : ∀ i, 0 ≤ gain i

namespace Warehouse

def energy (W : Warehouse) : ℕ → ℝ
  | 0 => W.init
  | i+1 => W.energy i + W.net i

def floorTime (W : Warehouse) : ℕ → ℝ
  | 0 => 0
  | i+1 => max (W.floorTime i) (W.energy (i+1)-W.cap i)

def rows (W : Warehouse) (i : ℕ) : Row :=
  ⟨W.floorTime (i+1),W.energy (i+1),W.gain i⟩

def ready (W : Warehouse) (i : ℕ) (b : ℝ) := min (W.cap i) (b+W.net i)

inductive Account (q : ℝ) (W : Warehouse) : ℕ → List Bool → ℝ → ℝ → Prop
  | initial : Account q W 0 [] W.init 0
  | skip {n plan b z} (old : Account q W n plan b z) (fit : 0 ≤ W.ready n b) :
      Account q W (n+1) (false::plan) (W.ready n b) z
  | take {n plan b z} (old : Account q W n plan b z) (fit : q ≤ W.ready n b) :
      Account q W (n+1) (true::plan) (W.ready n b-q) (z+W.gain n)

variable {q t b z : ℝ} {n : ℕ} {W : Warehouse} {plan : List Bool}

theorem mono (W : Warehouse) : Monotone W.floorTime := by
  apply monotone_nat_of_le_succ
  intro n
  rw [floorTime]
  exact le_max_left ..

theorem start (W : Warehouse) : 0 ≤ (W.rows 0).r := W.mono (Nat.zero_le 1)

theorem step_eq {x : ℝ} (W : Warehouse) (n : ℕ) (lo : W.floorTime n ≤ x) :
    W.ready n (W.energy n-x) = W.energy (n+1)-max x (W.rows n).r := by
  simp only [ready,rows,floorTime,energy,← max_assoc,max_eq_left lo]
  rcases le_total x (W.energy n + W.net n-W.cap n) with h|h
  · rw [max_eq_right h,min_eq_left (by linarith)]; ring
  · rw [max_eq_left h,min_eq_right (by linarith)]; ring

theorem of_play (hq : 0 < q) (p : Play q W.rows 0 n plan t z) :
    Account q W n plan (W.energy n-t) z ∧ W.floorTime n ≤ t := by
  induction p with
  | start => simp [energy,floorTime, Account.initial]
  | @skip n a t z p fit ih =>
    obtain ⟨p,lo⟩ := ih
    have k := W.step_eq n lo
    change max t (W.rows n).r ≤ W.energy (n+1) at fit
    exact ⟨by rw [← k]; exact Account.skip p (by linarith),le_max_right ..⟩
  | @take n a t z p fit ih =>
    obtain ⟨p,lo⟩ := ih
    have k := W.step_eq n lo
    change max t (W.rows n).r + q ≤ W.energy (n+1) at fit
    rw [← sub_sub,← k]
    exact ⟨Account.take p (by linarith),(le_max_right ..).trans (le_add_of_nonneg_right hq.le)⟩

theorem to_play (hq : 0 < q) (p : Account q W n plan b z) :
    Play q W.rows 0 n plan (W.energy n-b) z ∧ W.floorTime n ≤ W.energy n-b := by
  induction p with
  | initial => simp [energy,floorTime,Play.start]
  | @skip n a b z p fit ih =>
    obtain ⟨p,lo⟩ := ih
    have k := W.step_eq n lo
    rw [sub_sub_cancel] at k
    rw [k,sub_sub_cancel]
    exact ⟨Play.skip p (by change _ ≤ W.energy (n+1); linarith),le_max_right ..⟩
  | @take n a b z p fit ih =>
    obtain ⟨p,lo⟩ := ih
    have k := W.step_eq n lo
    rw [sub_sub_cancel] at k
    rw [k,sub_sub_eq_add_sub]
    have u : W.energy (n+1)+q-(W.energy (n+1)-max (W.energy n-b) (W.rows n).r) =
        max (W.energy n-b) (W.rows n).r + q := by ring
    rw [u]
    exact ⟨Play.take p (by change _ ≤ W.energy (n+1); linarith),
      (le_max_right ..).trans (le_add_of_nonneg_right hq.le)⟩

theorem needed (hq : 0 < q) (p : Account q W n plan b z) :
    ∀ i, i < n → W.floorTime (i+1) ≤ W.energy (i+1) := by
  induction p with
  | initial => intro i h; omega
  | @skip n a b z p fit ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i
      have k := W.step_eq n (to_play hq p).2
      rw [sub_sub_cancel] at k
      exact (le_max_right (W.energy n-b) (W.rows n).r).trans (by linarith)
    exact ih i e
  | @take n a b z p fit ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i
      have k := W.step_eq n (to_play hq p).2
      rw [sub_sub_cancel] at k
      exact (le_max_right (W.energy n-b) (W.rows n).r).trans (by linarith)
    exact ih i e

theorem valid (h : ∀ i, i < n → W.floorTime (i+1) ≤ W.energy (i+1)) :
    Valid W.rows n :=
  ⟨fun _ _ ij _ => W.mono (Nat.succ_le_succ ij),h,fun i _ => W.gain_nonneg i⟩

theorem stock_exact (hq : 0 < q) (h : ∀ i, i < n+1 → W.floorTime (i+1) ≤ W.energy (i+1)) :
    let A := W.rows
    let V := total q A (n+1)
    let B := certificate q A (n+1)
    (∃ b, Account q W (n+1) (back q (run q A (n+1)).trace (W.energy (n+1))) b V) ∧
    Covers A (n+1) B ∧ B.lines.length+(n+1) ≤ 2*(n+1) ∧ charge q A (n+1) B = V ∧
    (∀ s b z, Account q W (n+1) s b z → z ≤ V) := by
  obtain ⟨⟨t,p⟩,a,c,e,u⟩ := certified hq W.start (valid h)
  exact ⟨⟨_,(of_play hq p).1⟩,a,c,e,fun s b z k => u s _ z (to_play hq k).1⟩

theorem possible (hq : 0 < q) :
    (∃ plan b z, Account q W n plan b z) ↔
      ∀ i, i < n → W.floorTime (i+1) ≤ W.energy (i+1) := by
  constructor
  · rintro ⟨_,_,_,p⟩; exact needed hq p
  · intro h
    cases n with
    | zero => exact ⟨_,_,_,Account.initial⟩
    | succ n =>
      obtain ⟨b,p⟩ := (stock_exact hq h).1
      exact ⟨_,_,_,p⟩

end Warehouse
end Charge
