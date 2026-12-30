import Charge.Marks

/-!
Numerical encoding lemma for the C++ integral implementation, the geometric
packing bound of narrow storage, and whole-row accounting. Arithmetic is
unbounded. This file does not model machine overflow or allocator behavior.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

/-- Distinct nonnegative rationals of denominator at most S stay in
    strict order after scaling by R ≥ S² and rounding down. -/
theorem key_strict {u v a b S R : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a ≤ S) (ht : b ≤ S) (hr : S*S ≤ R) (h : u*b < v*a) :
    u*R/a < v*R/b := by
  apply Nat.succ_le_iff.mp
  rw [Nat.le_div_iff_mul_le hb]
  apply (Nat.mul_le_mul_right_iff ha).mp
  calc
    (u*R/a+1)*b*a = (u*R/a*a)*b + a*b := by ring
    _ ≤ (u*R)*b + R := Nat.add_le_add
        (Nat.mul_le_mul_right b (Nat.div_mul_le_self _ _)) ((Nat.mul_le_mul hs ht).trans hr)
    _ = (u*b+1)*R := by ring
    _ ≤ v*a*R := Nat.mul_le_mul_right R h
    _ = v*R*a := by ring

theorem key60 {u v a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : a ≤ 1000000000) (ht : b ≤ 1000000000) (h : u*b < v*a) :
    u*1152921504606846976/a < v*1152921504606846976/b :=
  key_strict ha hb hs ht (by decide) h

abbrev Span := ℝ × ℝ

def Pack (d H : ℝ) : ℝ → List Span → Prop
  | x,[] => x ≤ H
  | x,p::L => x ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2-p.1 ≤ d ∧
      (∀ z ∈ L, d < z.2-p.1) ∧ Pack d H p.2 L

theorem Pack.size {d H x : ℝ} {L : List Span} (hp : Pack d H x L) (hd : 0 < d) :
    (L.length:ℝ)*d ≤ 2*(H-x)+d := by
  match L with
  | [] => rw [Pack] at hp; simp; linarith
  | [a] =>
    rw [Pack,Pack] at hp
    simp
    linarith [hp.1,hp.2.1,hp.2.2.2.2]
  | a::b::L =>
    rw [Pack] at hp
    have hb := hp.2.2.2.1 b (by simp)
    have hl := hp.2.2.2.2
    rw [Pack] at hl
    have hr := Pack.size hl.2.2.2.2 hd
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [hp.1]
termination_by L.length

/-- One period may retire many rows or marks. Births, retirement
    and a bounded number of boundary touches determine the total. -/
inductive Scans (birth fringe : ℕ) : ℕ → ℕ → ℕ → Prop
  | nil : Scans birth fringe 0 0 0
  | step {i live work made gone touch} :
    Scans birth fringe i live work → made ≤ birth → gone ≤ live+made →
    touch ≤ gone+fringe →
    Scans birth fringe (i+1) (live+made-gone) (work+touch)

theorem Scans.amortized {birth fringe n live work : ℕ}
    (h : Scans birth fringe n live work) : live+work ≤ n*(birth+fringe) := by
  induction h with
  | nil => simp
  | step _ _ _ _ ih => rw [Nat.add_mul,Nat.one_mul]; omega

end Charge.WW
