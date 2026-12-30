import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Order.Ring.Nat

/-! An obstruction to sharing in binary AVL ropes. Tag selected leaves
with unique positive labels (in the application, zero-run lengths).
All other leaves receive zero. Even the number of distinct marked
subtree *contents*, ignoring all other payload, is large. -/
set_option autoImplicit false
namespace Charge.Shared

inductive Rope where
  | leaf : ℕ → Rope
  | fork : Rope → Rope → Rope
deriving DecidableEq
open Rope

def height : Rope → ℕ
 | leaf _ => 0
 | fork a b => max (height a) (height b)+1

def leaves : Rope → ℕ
 | leaf _ => 1
 | fork a b => leaves a + leaves b

def tags : Rope → List ℕ
 | leaf j => if j=0 then [] else [j]
 | fork a b => tags a ++ tags b

def AVL : Rope → Prop
 | leaf _ => True
 | fork a b => AVL a ∧ AVL b ∧ height a ≤ height b+1 ∧ height b ≤ height a+1

def subs : Rope → Finset Rope
 | leaf j => {leaf j}
 | fork a b => insert (fork a b) (subs a ∪ subs b)

def used (t : Rope) := (subs t).filter fun u => 0 < (tags u).length

def Spaced (k : ℕ) (t : Rope) :=
  ∀ u ∈ subs t, leaves u ≤ 2^(2*k) → (tags u).length ≤ 1

def levels (k : ℕ) (t : Rope) := min (k+1) ((height t+1)/2+1)
variable {s t a b : Rope} {k : ℕ}

theorem self (t : Rope) : t ∈ subs t := by cases t <;> simp [subs]

theorem inherits (h : s ∈ subs t) :
    height s ≤ height t ∧ ∀ j ∈ tags s, j ∈ tags t := by
  induction t with
  | leaf j =>
    simp only [subs,Finset.mem_singleton] at h
    subst s; exact ⟨le_rfl,fun _ l => l⟩
  | fork a b iha ihb =>
    simp only [subs,Finset.mem_insert,Finset.mem_union] at h
    rcases h with rfl|l|r
    · exact ⟨le_rfl,fun _ mem => mem⟩
    · obtain ⟨lt,h⟩ := iha l
      exact ⟨by simp only [height]; omega,fun j mem => List.mem_append_left _ (h j mem)⟩
    obtain ⟨lt,h⟩ := ihb r
    exact ⟨by simp only [height]; omega,fun j mem => List.mem_append_right _ (h j mem)⟩

theorem capacity (t : Rope) : leaves t ≤ 2^height t := by
  induction t with
  | leaf _ => simp [leaves,height]
  | fork a b iha ihb =>
    have l := Nat.pow_le_pow_right (n:=2) (by decide) (le_max_left (height a) (height b))
    have r := Nat.pow_le_pow_right (n:=2) (by decide) (le_max_right (height a) (height b))
    simp only [leaves,height,pow_succ]
    omega

theorem disjoint (h : (tags (fork a b)).Nodup) : Disjoint (used a) (used b) := by
  apply Finset.disjoint_left.mpr
  intro u ha hb
  obtain ⟨l,e⟩ := Finset.mem_filter.mp ha
  have r := (Finset.mem_filter.mp hb).1
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos e)
  have dj := (List.nodup_append.mp h).2.2
  exact dj j ((inherits l).2 _ hj) j ((inherits r).2 _ hj) rfl

theorem parts (h : (tags (fork a b)).Nodup) :
    (used (fork a b)).card = (used a).card + (used b).card +
        (if 0 < (tags (fork a b)).length then 1 else 0) := by
  have no : fork a b ∉ used a ∪ used b := by
    intro mem
    rcases Finset.mem_union.mp mem with l|r
    · have := (inherits (Finset.mem_filter.mp l).1).1
      simp only [height] at this; omega
    have := (inherits (Finset.mem_filter.mp r).1).1
    simp only [height] at this; omega
  have he : used (fork a b) = if 0 < (tags (fork a b)).length then
      insert (fork a b) (used a ∪ used b) else used a ∪ used b := by
    ext z
    by_cases eq : z=fork a b
    · subst z
      split <;> simp_all [used,subs]
    split <;> simp [used,subs,eq,or_and_right]
  rw [he]
  split <;> simp [no,Finset.card_union_of_disjoint (disjoint h)]

theorem obstruction (av : AVL t) (nd : (tags t).Nodup) (sp : Spaced k t) :
    levels k t * (tags t).length ≤ (used t).card := by
  induction t with
  | leaf j =>
    by_cases zero : j=0 <;> simp [levels,height,tags,used,subs,zero]
    exact ⟨leaf j,by simp [tags,zero]⟩
  | fork a b l r =>
    obtain ⟨la,rb,h1,h2⟩ := av
    obtain ⟨na,nb,_⟩ := List.nodup_append.mp nd
    have ll := l la na (fun u hu => sp u (by simp [subs,hu]))
    have rr := r rb nb (fun u hu => sp u (by simp [subs,hu]))
    rw [parts nd]
    by_cases small : height (fork a b) ≤ 2*k
    · have one := sp _ (self _) ((capacity _).trans (Nat.pow_le_pow_right (by decide) small))
      simp only [tags,List.length_append] at one ⊢
      have left : levels k (fork a b) ≤ levels k a + 1 := by
        simp only [height,levels]; omega
      have right : levels k (fork a b) ≤ levels k b + 1 := by
        simp only [height,levels]; omega
      rcases Nat.eq_zero_or_pos (tags a).length with le|le
      · rcases Nat.eq_zero_or_pos (tags b).length with re|re
        · simp [le,re]
        have e : (tags b).length = 1 := by omega
        simp only [le,e,Nat.zero_add,Nat.mul_one] at *; rw [if_pos (by decide)]; omega
      have e : (tags a).length = 1 := by omega
      have z : (tags b).length = 0 := by omega
      simp only [z,e,Nat.add_zero,Nat.mul_one] at *; rw [if_pos (by decide)]; omega
    have left : levels k (fork a b) = levels k a := by
      simp only [height,levels] at *; omega
    have right : levels k (fork a b) = levels k b := by
      simp only [height,levels] at *; omega
    rw [← left] at ll
    rw [← right] at rr
    rw [tags,List.length_append,Nat.mul_add]
    omega

theorem space (av : AVL t) (nd : (tags t).Nodup) (sp : Spaced k t)
    (big : 2^(2*k) < leaves t) :
    (k+1) * (tags t).length ≤ (subs t).card := by
  have h : 2*k < height t := lt_of_not_ge fun ke =>
    (not_lt.mpr ((capacity t).trans (Nat.pow_le_pow_right (by decide) ke))) big
  have eq : levels k t = k+1 := by simp only [levels]; omega
  rw [← eq]
  exact (obstruction av nd sp).trans (Finset.card_le_card (Finset.filter_subset _ _))

end Charge.Shared
