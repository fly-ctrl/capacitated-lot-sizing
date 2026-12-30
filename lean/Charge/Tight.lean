import Charge.Cover
import Mathlib.Order.Interval.Finset.Nat

/-! The public verifier only needs a count and the next multiple of q,
even when a submitted interval is longer than its number of activities.
The certificate list here has explicit singleton lines too. -/
set_option autoImplicit false
noncomputable section
namespace Charge.Check
open Finset

def tight (q : ℝ) (A : Input) (S : Finset ℕ) (u : Interval) :=
  let k := (span S u.a u.c).card
  k = u.c+1-u.a ∨ (A u.c).d < (A u.a).r + ((k:ℝ)+1)*q

def price (B : List Interval) (j : ℕ) := (B.map (Interval.pays j)).sum

structure Witness (q : ℝ) (A : Input) (n : ℕ) (S : Finset ℕ) (B : List Interval) : Prop where
  ok : Packed q A n S
  intervals : ∀ u ∈ B, u.good n ∧ tight q A S u
  cover : ∀ j, j < n → (A j).w ≤ price B j
  selected : ∀ j ∈ S, price B j = (A j).w

variable {q : ℝ} {A : Input} {S T : Finset ℕ} {n : ℕ} {u : Interval} {B : List Interval}

theorem len (S : Finset ℕ) (u : Interval) :
    (span S u.a u.c).card ≤ u.c+1-u.a := by
  have sb : span S u.a u.c ⊆ Icc u.a u.c :=
    fun _ h => mem_Icc.mpr (mem_filter.mp h).2
  exact (card_le_card sb).trans (by rw [Nat.card_Icc])

theorem count (h : tight q A S u) (good : u.good n)
    (hq : 0 < q) (v : Valid A n) (p : Packed q A n T) :
    (span T u.a u.c).card ≤ (span S u.a u.c).card := by
  rcases h with e|e
  · rw [e]; exact len _ _
  by_contra! bad
  have bound := (v.order _ _ good.1 good.2.1).trans (v.fits _ good.2.1)
  have lt := (room_spec hq bound _).mp
    ((Nat.succ_le_of_lt bad).trans (p.sections _ _ good.1 good.2.1))
  push_cast at lt
  exact not_lt.mpr lt e

theorem line (h : tight q A S u) (good : u.good n)
    (hq : 0 < q) (v : Valid A n) (p : Packed q A n T) :
    ∑ j ∈ T, u.pays j ≤ ∑ j ∈ S, u.pays j := by
  simp only [Interval.pays,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count h good hq v p)) good.2.2.le

theorem all (h : ∀ u ∈ B, u.good n ∧ tight q A S u)
    (hq : 0 < q) (v : Valid A n) (p : Packed q A n T) :
    ∑ j ∈ T, price B j ≤ ∑ j ∈ S, price B j := by
  induction B with
  | nil => simp [price]
  | cons u us ih =>
    obtain ⟨good,k⟩ := h u List.mem_cons_self
    simp only [price,List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (line k good hq v p) (ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu)))

theorem sound (h : Witness q A n S B) (hq : 0 < q) (v : Valid A n) (p : Packed q A n T) :
    ∑ j ∈ T, (A j).w ≤ ∑ j ∈ S, (A j).w :=
  (sum_le_sum fun _ hj => h.cover _ (mem_range.mp (p.bounded hj))).trans
    ((all h.intervals hq v p).trans_eq (sum_congr rfl h.selected))


/-- Equality forces every positively priced constraint to bind. -/
theorem binds (hq : 0 < q) (v : Valid A n) (p : Packed q A n S)
    (ok : ∀ u ∈ B, u.good n)
    (e : (B.map (Interval.fee q A)).sum = ∑ j ∈ S, price B j) :
    ∀ u ∈ B, tight q A S u := by
  induction B with
  | nil => simp
  | cons a b ih =>
    have good := ok a List.mem_cons_self
    have rest : ∀ u ∈ b, u.good n := fun _ hu => ok _ (List.mem_cons_of_mem _ hu)
    have bound := line_sum p b rest
    have one := charge_line p a good
    simp only [price,List.map_cons,List.sum_cons,sum_add_distrib] at e
    have eq : ∑ j ∈ S, Interval.pays j a = Interval.fee q A a := by linarith
    have hd := (v.order _ _ good.1 good.2.1).trans (v.fits _ good.2.1)
    have sat : (span S a.a a.c).card = room q A a.a a.c := by
      simp only [Interval.pays,Interval.fee,← sum_filter,sum_const,nsmul_eq_mul] at eq
      rw [mul_comm] at eq
      exact Nat.cast_injective (mul_left_cancel₀ good.2.2.ne' eq)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · right
      have h : ¬((span S u.a u.c).card + 1) ≤ room q A u.a u.c := by omega
      rw [room_spec hq hd] at h
      push_cast at h
      exact lt_of_not_ge h
    exact ih rest (by unfold price; linarith) u hu

def singles (f : ℕ → ℝ) : ℕ → List Interval
  | 0 => []
  | i+1 => if 0 < f i then ⟨i,i,f i⟩::singles f i else singles f i

theorem few (f : ℕ → ℝ) (n : ℕ) : (singles f n).length ≤ n := by
  induction n with
  | zero => simp [singles]
  | succ n ih => rw [singles]; split
                 · rw [List.length_cons]; omega
                 · omega

theorem one_price {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) (n j : ℕ) :
    price (singles f n) j = if j < n then f j else 0 := by
  induction n with
  | zero => simp [singles,price]
  | succ n ih =>
    by_cases h : 0 < f n
    · rw [singles,if_pos h]
      simp only [price,List.map_cons,List.sum_cons,Interval.pays] at *
      rw [ih]
      by_cases e : j=n
      · subst j; simp
      simp [show ¬(n ≤ j ∧ j ≤ n) by omega,show j<n+1 ↔ j<n by omega]
    rw [singles,if_neg h,ih]
    by_cases e : j=n
    · subst j; simp [le_antisymm (not_lt.mp h) (hf n)]
    simp [show j<n+1 ↔ j<n by omega]

theorem single_mem {f : ℕ → ℝ} (h : u ∈ singles f n) :
    ∃ j, j<n ∧ 0<f j ∧ u = ⟨j,j,f j⟩ := by
  induction n with
  | zero => simp [singles] at h
  | succ n ih =>
    rw [singles] at h
    split at h
    · rename_i yes
      rcases List.mem_cons.mp h with e|m
      · exact ⟨_,by omega,yes,e⟩
      obtain ⟨j,jl,w,e⟩ := ih m
      exact ⟨j,by omega,w,e⟩
    obtain ⟨j,jl,w,e⟩ := ih h
    exact ⟨j,by omega,w,e⟩

def exportLines (E : Cover) (n : ℕ) := E.lines ++ singles E.supplement n

theorem complete {E : Cover} (hq : 0 < q) (v : Valid A n) (p : Packed q A n S)
    (h : Covers A n E) (eq : charge q A n E = ∑ j ∈ S, (A j).w) :
    Witness q A n S (exportLines E n) := by
  have points : ∀ j ∈ S, (A j).w ≤ price E.lines j + E.supplement j :=
    fun _ hj => h.2.2 _ (mem_range.mp (p.bounded hj))
  have a := sum_le_sum points
  rw [sum_add_distrib] at a
  have b := line_sum p E.lines h.1
  have c := sum_le_sum_of_subset_of_nonneg p.bounded (fun j _ _ => h.2.1 j)
  unfold charge at eq
  unfold price at a
  have bind := binds hq v p h.1 (by unfold price; linarith)
  have tightEq := (sum_eq_sum_iff_of_le points).mp (by rw [sum_add_distrib]; unfold price; linarith)
  have pays (j : ℕ) (hj : j<n) :
      price (exportLines E n) j = price E.lines j + E.supplement j := by
    have paySingle := one_price h.2.1 n j
    simp only [price,exportLines,List.map_append,List.sum_append] at *
    rw [paySingle,if_pos hj]
  refine ⟨p,?_,fun j hj => by rw [pays j hj]; exact h.2.2 j hj,
    fun j hj => by rw [pays j (mem_range.mp (p.bounded hj)),← tightEq j hj]⟩
  intro u hu
  rcases List.mem_append.mp hu with l|r
  · exact ⟨h.1 u l,bind u l⟩
  obtain ⟨j,jl,wp,rfl⟩ := single_mem r
  have js : j ∈ S := by
    by_contra no
    have sub : insert j S ⊆ range n := insert_subset (mem_range.mpr jl) p.bounded
    have extra := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h.2.1 i)
    rw [sum_insert no] at extra
    linarith
  refine ⟨⟨le_rfl,jl,wp⟩,Or.inl ?_⟩
  have e : span S j j = {j} := by
    ext i
    simp only [span,mem_filter,mem_singleton]
    constructor
    · intro m; omega
    rintro rfl; exact ⟨js,le_rfl,le_rfl⟩
  change (span S j j).card = j+1-j
  rw [e,card_singleton]; omega

theorem generated (hq : 0 < q) {t₀ : ℝ} (h₀ : t₀ ≤ (A 0).r) (v : Valid A (n+1)) :
    let B := exportLines (certificate q A (n+1)) (n+1)
    B.length ≤ 2*(n+1) ∧ ∃ S, Witness q A (n+1) S B ∧ ∑ j ∈ S, (A j).w = total q A (n+1) := by
  obtain ⟨⟨t,p⟩,h,f,eq,_⟩ := certified hq h₀ v
  obtain ⟨S,k,_,e⟩ := projection hq p v
  exact ⟨by simp only [exportLines,List.length_append]; exact le_trans (Nat.add_le_add_left (few _ _) _) f,
    S, complete hq v k h (eq.trans e), e.symm⟩

end Charge.Check
