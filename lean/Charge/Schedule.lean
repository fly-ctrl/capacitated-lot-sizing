import Charge.Stock
import Mathlib.Data.Finset.Max

/-! Scheduling with arbitrary starts and no assumed order. -/
set_option autoImplicit false
noncomputable section
namespace Charge
open Finset

def OrderedEnds (A : Input) (n : ℕ) :=
  ∀ i j, i ≤ j → j < n → (A i).d ≤ (A j).d
def Apart (q : ℝ) (S : Finset ℕ) (start : ℕ → ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → start i + q ≤ start j ∨ start j + q ≤ start i

structure Schedule (q : ℝ) (A : Input) (n : ℕ) (S : Finset ℕ) (start : ℕ → ℝ) : Prop where
  members : S ⊆ range n
  fits : ∀ i ∈ S, (A i).r ≤ start i ∧ start i+q ≤ (A i).d
  disjoint : Apart q S start

variable {q a b t₀ : ℝ} {A : Input} {n i : ℕ} {S : Finset ℕ} {s : ℕ → ℝ}

theorem volume (hq : 0 < q) (h : Apart q S s) (ab : a ≤ b)
    (bounds : ∀ i ∈ S, a ≤ s i ∧ s i+q ≤ b) : a + S.card*q ≤ b := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|e
    · subst S; simpa
    obtain ⟨i,hi,mi⟩ := S.exists_min_image s e
    obtain ⟨l,r⟩ := bounds i hi
    have hh : Apart q (S.erase i) s :=
      fun u hu v hv => h u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
    have bd : ∀ j ∈ S.erase i, s i+q ≤ s j ∧ s j+q ≤ b := by
      intro j hj
      obtain ⟨ne,hj'⟩ := mem_erase.mp hj
      refine ⟨?_,(bounds j hj').2⟩
      rcases h i hi j hj' (Ne.symm ne) with k|k
      · exact k
      linarith [mi j hj']
    have short := ih _ (erase_ssubset hi) hh r bd
    have size : S.card = (S.erase i).card+1 := by
      have := card_pos.mpr e
      rw [card_erase_of_mem hi]
      omega
    rw [size]
    push_cast
    linarith

theorem schedule_packed (hq : 0 < q) (v : Valid A n) (ends : OrderedEnds A n)
    (h : Schedule q A n S s) : Packed q A n S := by
  refine ⟨h.members,?_⟩
  intro a c ac cn
  have hd := (v.order a c ac cn).trans (v.fits c cn)
  rw [room_spec hq hd]
  apply volume (s:=s) hq _ hd
  · intro j hj
    obtain ⟨mem,aj,jc⟩ := mem_filter.mp hj
    exact ⟨(v.order a j aj (by omega)).trans (h.fits j mem).1,
      (h.fits j mem).2.trans (ends j c jc cn)⟩
  · intro i hi j hj
    exact h.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1

def beginAt (q : ℝ) (A : Input) (t₀ : ℝ) (S : Finset ℕ) (i : ℕ) :=
  max (clock q A t₀ S i) (A i).r

theorem increasing (hq : 0 < q) (A : Input) (t₀ : ℝ) (S : Finset ℕ) :
    Monotone (clock q A t₀ S) := by
  apply monotone_nat_of_le_succ
  intro i
  simp only [clock]
  exact (le_max_left ..).trans (le_add_of_nonneg_right (by split <;> linarith))

theorem selected (A : Input) (q t₀ : ℝ) (hi : i ∈ S) :
    beginAt q A t₀ S i+q = clock q A t₀ S (i+1) := by
  simp [beginAt,clock,hi]

theorem order_starts (hq : 0 < q) (A : Input) (t₀ : ℝ) {j : ℕ}
    (hi : i ∈ S) (lt : i < j) :
    beginAt q A t₀ S i+q ≤ beginAt q A t₀ S j := by
  rw [selected A q t₀ hi]
  exact (increasing hq A t₀ S lt).trans (le_max_left ..)

theorem packed_schedule (hq : 0 < q) (v : Valid A n) (h₀ : t₀ ≤ (A 0).r)
    (p : Packed q A n S) : Schedule q A n S (beginAt q A t₀ S) := by
  refine ⟨p.bounded,?_,?_⟩
  · intro i hi
    refine ⟨le_max_right ..,?_⟩
    have hn := mem_range.mp (p.bounded hi)
    rw [selected A q t₀ hi]
    have hd := (v.order 0 i (by omega) hn).trans (v.fits i hn)
    apply clock_le h₀ (v.shorten hn) (h₀.trans hd)
    intro a ha
    have e : after (chosen S (i+1)) a = span S a i := by
      ext j; simp [after,chosen,span,Nat.lt_succ_iff,and_assoc,and_comm]
    rw [e]
    have d := (v.order a i (by omega) hn).trans (v.fits i hn)
    exact (room_spec hq d _).mp (p.sections _ _ (by omega) hn)
  · intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with l|g
    · exact Or.inl (order_starts hq A t₀ hi l)
    · exact Or.inr (order_starts hq A t₀ hj g)

theorem agreeable (hq : 0 < q) (v : Valid A n) (ends : OrderedEnds A n) :
    (∃ s, Schedule q A n S s) ↔ Packed q A n S := by
  constructor
  · rintro ⟨s,h⟩; exact schedule_packed hq v ends h
  · exact fun p => ⟨_,packed_schedule hq v le_rfl p⟩

theorem optimal_schedule (hq : 0 < q) (v : Valid A (n+1)) (ends : OrderedEnds A (n+1)) :
    let V := total q A (n+1)
    (∃ S s, Schedule q A (n+1) S s ∧ V = ∑ j ∈ S, (A j).w) ∧
    ∀ S s, Schedule q A (n+1) S s → ∑ j ∈ S, (A j).w ≤ V := by
  obtain ⟨⟨t,p⟩,u⟩ := exact hq le_rfl v
  obtain ⟨T,k,_,e⟩ := projection hq p v
  refine ⟨⟨T,_,packed_schedule hq v le_rfl k,e⟩,?_⟩
  intro S s h
  obtain ⟨b,p⟩ := packed_play hq v (schedule_packed hq v ends h) le_rfl
  exact u _ _ _ p

end Charge
