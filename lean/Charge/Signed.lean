import Charge.Tight

/-!
Keep every window. Set a negative reward to zero, then remove any
nonpositive selections. Signed soundness uses no reward hypothesis.
The comparison is over packed subsets, equivalent to time-feasible sets
because rewards play no role in either feasibility test.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.Signed
open Finset

def clamp (A : Input) : Input := fun i => { A i with w := max 0 (A i).w }
def retain (A : Input) (S : Finset ℕ) := S.filter fun j => 0 < (A j).w

variable {q t₀ t z : ℝ} {A : Input} {n : ℕ} {S T : Finset ℕ} {b : List Bool}
  {B : List Interval}

theorem valid (order : ∀ i j, i ≤ j → j < n → (A i).r ≤ (A j).r)
    (fits : ∀ i, i < n → (A i).r ≤ (A i).d) : Valid (clamp A) n :=
  ⟨order,fits,fun _ _ => le_max_left _ _⟩

theorem same (h : Packed q A n S) : Packed q (clamp A) n S := ⟨h.bounded,h.sections⟩
theorem original (h : Packed q (clamp A) n S) : Packed q A n S := ⟨h.bounded,h.sections⟩

theorem subset (h : Packed q (clamp A) n S) : Packed q (clamp A) n (retain A S) := by
  have sub : retain A S ⊆ S := filter_subset _ _
  refine ⟨sub.trans h.bounded,fun a c ac cn => ?_⟩
  apply le_trans _ (h.sections a c ac cn)
  exact card_le_card fun j hj => mem_filter.mpr ⟨sub (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩

theorem value (A : Input) (S : Finset ℕ) :
    ∑ j ∈ retain A S, (A j).w = ∑ j ∈ S, (clamp A j).w := by
  rw [retain,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hp : 0 < (A j).w
  · simp [clamp,hp,max_eq_right hp.le]
  simp [clamp,hp,max_eq_left (le_of_not_gt hp)]

theorem unchanged (A : Input) (S : Finset ℕ) :
    ∑ j ∈ retain A S, (clamp A j).w = ∑ j ∈ retain A S, (A j).w := by
  apply sum_congr rfl
  intro j hj
  exact max_eq_right (mem_filter.mp hj).2.le

theorem sound (h : Check.Witness q A n S B) (hq : 0 < q)
    (v : Valid (clamp A) n) (u : Packed q A n T) :
    ∑ j ∈ T, (A j).w ≤ ∑ j ∈ S, (A j).w :=
  (sum_le_sum fun _ hj => h.cover _ (mem_range.mp (u.bounded hj))).trans
    ((Check.all (A:=clamp A) h.intervals hq v (same u)).trans_eq (sum_congr rfl h.selected))

theorem generated (hq : 0 < q) (h₀ : t₀ ≤ (A 0).r) (v : Valid (clamp A) (n+1)) :
    let B := Check.exportLines (certificate q (clamp A) (n+1)) (n+1)
    B.length ≤ 2*(n+1) ∧
    ∃ T, Check.Witness q A (n+1) T B ∧ (∀ j ∈ T, 0 < (A j).w) ∧
      ∑ j ∈ T, (A j).w = total q (clamp A) (n+1) := by
  obtain ⟨sz,S,w,eq⟩ := Check.generated (A:=clamp A) hq h₀ v
  obtain ⟨_,cov,_,fee,_⟩ := certified (A:=clamp A) hq h₀ v
  have fit := subset w.ok
  have score := (value A S).trans eq
  have e := fee.trans (eq.symm.trans ((value A S).symm.trans (unchanged A S).symm))
  have vc := Check.complete hq v fit cov e
  refine ⟨sz,retain A S,⟨original fit,vc.intervals,?_,?_⟩,?_,score⟩
  · exact fun j hj => (le_max_right _ _).trans (vc.cover _ hj)
  · exact fun j hj => (vc.selected j hj).trans (max_eq_right (mem_filter.mp hj).2.le)
  · exact fun _ hj => (mem_filter.mp hj).2

theorem majorant (h : Play q A t₀ n b t z) :
    ∃ z', Play q (clamp A) t₀ n b t z' ∧ z ≤ z' := by
  induction h with
  | start => exact ⟨0,.start,le_rfl⟩
  | skip _ fit ih =>
    obtain ⟨z',p,le⟩ := ih
    exact ⟨z',.skip p fit,le⟩
  | take _ fit ih =>
    obtain ⟨z',p,le⟩ := ih
    exact ⟨_,.take p fit,add_le_add le (le_max_right _ _)⟩

theorem prune (hq : 0 < q) (h : Play q (clamp A) t₀ n b t z) :
    ∃ c u, Play q A t₀ n c u z ∧ u ≤ t := by
  induction h with
  | start => exact ⟨_,_,.start,le_rfl⟩
  | @skip n b t z _ fit ih =>
    obtain ⟨c,u,p,le⟩ := ih
    have m := max_le_max le (le_refl (A n).r)
    exact ⟨_,_,.skip p (m.trans fit),m⟩
  | @take n b t z _ fit ih =>
    obtain ⟨c,u,p,le⟩ := ih
    have m : max u (A n).r ≤ max t (A n).r := max_le_max le le_rfl
    by_cases hw : 0 < (A n).w
    · have r := add_le_add_left m q
      simp only [clamp,max_eq_right hw.le]
      exact ⟨_,_,.take p (r.trans fit),r⟩
    have r := m.trans (le_add_of_nonneg_right hq.le)
    simp only [clamp,max_eq_left (le_of_not_gt hw),add_zero]
    exact ⟨_,_,.skip p (r.trans fit),r⟩

theorem optimal (hq : 0 < q) (h₀ : t₀ ≤ (A 0).r) (v : Valid (clamp A) (n+1)) :
    let V := total q (clamp A) (n+1)
    (∃ b t, Play q A t₀ (n+1) b t V) ∧
    ∀ b t z, Play q A t₀ (n+1) b t z → z ≤ V := by
  obtain ⟨⟨_,play⟩,_,_,_,ub⟩ := certified (A:=clamp A) hq h₀ v
  obtain ⟨c,u,r,_⟩ := prune hq play
  refine ⟨⟨c,u,r⟩,fun b t z h => ?_⟩
  obtain ⟨_,p,e⟩ := majorant h
  exact e.trans (ub _ _ _ p)

end Charge.Signed
