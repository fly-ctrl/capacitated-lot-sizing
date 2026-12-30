import Std

/-!
  Center reduction for fixed-width resource windows. All positions in this
  file use zero-based cuts. The prefix quantity p counts money spent, so one
  step increases p by zero or q. Entry endpoints refer to the item after a
  cut and exit endpoints to the item before a cut. The exchange lemma uses
  natural rewards. There is no sorting primitive in this specification.
-/
namespace EqualCharge.Kernel
set_option autoImplicit false

/-- A collection of release endpoints, exit release endpoints and cumulative spend. -/
structure Trace where
  start : Nat → Nat
  stop : Nat → Nat
  paid : Nat → Nat

def Valid (n q : Nat) (x : Trace) : Prop :=
  (∀ i, i < n → x.paid (i+1) = x.paid i ∨ x.paid (i+1) = x.paid i + q) ∧
  (∀ i j, i < j → j ≤ n → x.start i ≤ x.stop j)

def Feasible (n C : Nat) (x : Trace) : Prop :=
  ∀ i j, i < j → j ≤ n →
    x.start i + x.paid j ≤ x.stop j + C + x.paid i

theorem slope {n q : Nat} {x : Trace} (ok : Valid n q x)
    {i j : Nat} (ij : i ≤ j) (endj : j ≤ n) :
    x.paid j ≤ x.paid i + (j-i)*q := by
  induction j with
  | zero => simp [show i = 0 by omega]
  | succ j ih =>
    by_cases t : i = j+1
    · rw [t]; simp
    · have h := ih (by omega) (by omega)
      have z := ok.1 j endj
      rw [show j+1-i = (j-i)+1 by omega, Nat.add_mul, Nat.one_mul]
      omega

theorem short {n q C b : Nat} {x : Trace} (ok : Valid n q x) (cap : b*q ≤ C)
    {i j : Nat} (ij : i < j) (endj : j ≤ n) (len : j-i ≤ b) :
    x.start i + x.paid j ≤ x.stop j + C + x.paid i := by
  have h := slope ok (Nat.le_of_lt ij) endj
  have d := ok.2 i j ij endj
  have v := Nat.mul_le_mul_right q len
  omega

/-- h left items, h+f central items, t right items.
    Exactly f paid central items were removed. -/
def Related (h f t q : Nat) (wide tight : Trace) : Prop :=
    (∀ i, i < h → wide.start i = tight.start i ∧ wide.paid i = tight.paid i) ∧
    (∀ j, 2*h < j → j ≤ 2*h+t →
      wide.stop (j+f) = tight.stop j ∧ wide.paid (j+f) = tight.paid j + f*q)

theorem compression (h f t q C : Nat) (wide tight : Trace) (tail : t ≤ h)
    (enough : 2*h*q ≤ C) (x : Valid (2*h+t+f) q wide)
    (y : Valid (2*h+t) q tight) (same : Related h f t q wide tight) :
    Feasible (2*h+t+f) (C+f*q) wide ↔ Feasible (2*h+t) C tight := by
  constructor
  · intro full i j ij endj
    by_cases small : j-i ≤ 2*h
    · exact short y enough ij endj small
    obtain ⟨a,b⟩ := same.1 i (by omega)
    obtain ⟨c,d⟩ := same.2 j (by omega) endj
    have w := full i (j+f) (by omega) (by omega)
    omega
  · intro cut i j ij endj
    by_cases small : j-i ≤ 2*h+f
    · exact short x (by rw [Nat.add_mul]; omega) ij endj small
    obtain ⟨a,b⟩ := same.1 i (by omega)
    obtain ⟨c,d⟩ := same.2 (j-f) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at c d
    have w := cut i (j-f) (by omega) (by omega)
    omega

theorem swap_low (p : Nat) (takenLow missedHigh : List Nat)
    (cheap : ∀ x ∈ takenLow, x ≤ p) (dear : ∀ y ∈ missedHigh, p ≤ y) :
    takenLow.sum ≤ missedHigh.sum + (takenLow.drop missedHigh.length).sum := by
  induction missedHigh generalizing takenLow with
  | nil => simp
  | cons y ys ih =>
    cases takenLow with
    | nil => simp
    | cons x xs =>
      have one := cheap x (by simp)
      have two := dear y (by simp)
      have more := ih xs (fun v hv => cheap v (by simp [hv]))
        (fun v hv => dear v (by simp [hv]))
      simp only [List.sum_cons, List.length_cons, List.drop_succ_cons]
      omega

/-- For fixed outer choices, a window has room for at least all f forced
    items. If the current central selection fits every such allowance, a
    no-worse one containing the forced items also fits them all. -/
theorem force (p : Nat) (takenLow takenHigh missedHigh rooms : List Nat)
    (cheap : ∀ x ∈ takenLow, x ≤ p) (dear : ∀ y ∈ missedHigh, p ≤ y)
    (capacity : ∀ k ∈ rooms, takenHigh.length + missedHigh.length ≤ k)
    (feasible : ∀ k ∈ rooms, takenHigh.length + takenLow.length ≤ k) :
    ∃ retained : List Nat,
    retained.Sublist takenLow ∧
    takenHigh.sum + takenLow.sum ≤ takenHigh.sum + missedHigh.sum + retained.sum ∧
    ∀ k ∈ rooms, takenHigh.length + missedHigh.length + retained.length ≤ k := by
  refine ⟨takenLow.drop missedHigh.length, List.drop_sublist _ _, ?_, ?_⟩
  · have := swap_low p takenLow missedHigh cheap dear
    omega
  · intro k mem
    have := capacity k mem
    have x := feasible k mem
    rw [List.length_drop]
    omega

#print axioms slope
#print axioms short
#print axioms compression
#print axioms swap_low
#print axioms force
end EqualCharge.Kernel

