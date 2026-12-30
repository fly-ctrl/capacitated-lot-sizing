import Charge.Lots
import Charge.Tight

/-!
Setup-only, at most one batch per period. The certificate is evaluated
on the actual zero quantities of a physical plan, even if free opening
permissions were left unused. A Play is not part of the checked witness.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.Plant
open Finset

/-- Physical production lists are newest first. -/
def idle : List ℝ → Finset ℕ
  | [] => ∅
  | u::L => if u = 0 then insert L.length (idle L) else idle L

variable {P : Plant} {q b z : ℝ} {n : ℕ} {prod : List ℝ} {B : List Interval}

theorem Physical.horizon (h : P.Physical q n prod b z) : prod.length = n := by
  induction h with
  | start => rfl
  | supply _ _ _ _ _ _ ih => simpa using ih

theorem Physical.idle_data (h : P.Physical q n prod b z) (hq : 0 < q) :
    Packed q (P.data q) n (idle prod) ∧
    Ready q (P.data q) n (idle prod) (P.net q n-b) ∧
    P.spend n-z = ∑ j ∈ idle prod, (P.data q j).w := by
  induction h with
  | start =>
    exact ⟨⟨empty_subset _,fun _ _ _ e => by omega⟩,fun _ e => by omega,by simp [spend,idle]⟩
  | @supply n L v c u y hp hlo hhi nn cap bal ih =>
    obtain ⟨pack,ready,score⟩ := ih
    obtain ⟨_,_,_,_,rel,_⟩ := closed hp
    have fit : P.net q (n+1)-y ≤ (P.data q n).d := sub_le_self _ nn
    have vld := valid (necessary hq (closed (.supply hp hlo hhi nn cap bal)).choose_spec.choose_spec.1)
    have pre : max (P.net q n-v) (P.data q n).r ≤ P.net q n-v := max_le le_rfl rel
    rw [idle,hp.horizon,spend]
    by_cases hu : u = 0
    · have next : max (P.net q n-v) (P.data q n).r + q ≤ P.net q (n+1)-y := by
        rw [net]; linarith
      have r : Ready q (P.data q) (n+1) (insert n (idle L)) (P.net q (n+1)-y) :=
        fun _ i => (ready_buy pack.bounded ready _ i).trans next
      have fresh : n ∉ idle L := fun e => Nat.lt_irrefl n (mem_range.mp (pack.bounded e))
      rw [if_pos hu, if_neg (not_lt.mpr hu.le),sum_insert fresh]
      refine ⟨extend_buy hq vld pack r fit,r,?_⟩
      change P.spend n + P.fee n - (c+0) = P.fee n + _
      linarith
    have next : max (P.net q n-v) (P.data q n).r ≤ P.net q (n+1)-y := by
      rw [net]; linarith
    have r : Ready q (P.data q) (n+1) (idle L) (P.net q (n+1)-y) :=
      fun _ i => (ready_skip pack.bounded ready _ i).trans next
    rw [if_neg hu,if_pos (lt_of_le_of_ne hlo (Ne.symm hu))]
    exact ⟨extend hq vld pack r fit,r,by linarith⟩

theorem idle_sound (hq : 0 < q) (h : P.Physical q n prod 0 z)
    (w : Check.Witness q (P.data q) n (idle prod) B) :
    ∀ L b c, P.Physical q n L b c → z ≤ c := by
  have v := valid ((possible hq).mp ⟨_,_,h⟩)
  have payment := (h.idle_data hq).2.2
  intro L y c p
  obtain ⟨pk,_,amount⟩ := p.idle_data hq
  linarith [Check.sound w hq v pk]

theorem idle_generated (hq : 0 < q) (ok : P.Works q (n+1)) :
    let B := Check.exportLines (certificate q (P.data q) (n+1)) (n+1)
    B.length ≤ 2*(n+1) ∧
    Check.Witness q (P.data q) (n+1) (idle (P.schedule q (n+1))) B := by
  have v := valid ok
  obtain ⟨_,cov,len,eq,_⟩ := certified (t₀:=0) hq le_rfl v
  obtain ⟨fit,_,score⟩ := (optimal hq ok).1.idle_data hq
  refine ⟨?_,Check.complete hq v fit cov ?_⟩
  · simp only [Check.exportLines,List.length_append]
    exact le_trans (Nat.add_le_add_left (Check.few _ _) _) len
  · linarith

end Charge.Plant
