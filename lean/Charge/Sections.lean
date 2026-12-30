import Charge.Ledger
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Projection from the independent execution semantics to capacity
inequalities. In the converse direction the same inequalities suffice. -/
set_option autoImplicit false
noncomputable section
namespace Charge
open Finset

def span (S : Finset ℕ) (a c : ℕ) := S.filter fun j => a ≤ j ∧ j ≤ c
def after (S : Finset ℕ) (a : ℕ) := S.filter fun j => a ≤ j

structure Packed (q : ℝ) (A : Input) (n : ℕ) (S : Finset ℕ) : Prop where
  bounded : S ⊆ range n
  sections : ∀ a c, a ≤ c → c < n → (span S a c).card ≤ room q A a c

def Ready (q : ℝ) (A : Input) (n : ℕ) (S : Finset ℕ) (t : ℝ) :=
  ∀ a, a < n → (A a).r + ((after S a).card : ℝ)*q ≤ t

variable {q t₀ t z : ℝ} {A : Input} {S : Finset ℕ} {n : ℕ} {b : List Bool}

theorem finish_span (hs : S ⊆ range (n+1)) (a : ℕ) : span S a n = after S a :=
  filter_congr fun _ hj => and_iff_left (Nat.le_of_lt_succ (mem_range.mp (hs hj)))

theorem extend (hq : 0 < q) (v : Valid A (n+1)) (p : Packed q A n S)
    (ht : Ready q A (n+1) S t) (fit : t ≤ (A n).d) :
    Packed q A (n+1) S := by
  have sub := p.bounded.trans (range_mono (Nat.le_succ n))
  refine ⟨sub,?_⟩
  intro a c ac cn
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ cn) with e|e
  · subst c
    have hd := (v.order a n ac (by omega)).trans (v.fits n (by omega))
    rw [finish_span sub,room_spec hq hd]
    exact (ht _ (by omega)).trans fit
  exact p.sections _ _ ac e

theorem old_after (hs : S ⊆ range n) : after S n = ∅ := by
  ext j
  simp only [after,mem_filter,notMem_empty,iff_false]
  intro h
  exact Nat.not_le.mpr (mem_range.mp (hs h.1)) h.2

theorem ready_skip (hs : S ⊆ range n) (h : Ready q A n S t) :
    Ready q A (n+1) S (max t (A n).r) := by
  intro a ha
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with e|e
  · subst a; simp [old_after hs]
  exact (h _ e).trans (le_max_left ..)

theorem ready_buy (hs : S ⊆ range n) (h : Ready q A n S t) :
    Ready q A (n+1) (insert n S) (max t (A n).r+q) := by
  intro a ha
  have k := ready_skip hs h a ha
  have fresh : n ∉ after S a := by
    intro u
    exact Nat.lt_irrefl n (mem_range.mp (hs (mem_filter.mp u).1))
  have f : after (insert n S) a = insert n (after S a) := by
    rw [after,filter_insert,if_pos (Nat.le_of_lt_succ ha)]; rfl
  rw [f,card_insert_of_notMem fresh]
  push_cast
  linarith

theorem extend_buy (hq : 0 < q) (v : Valid A (n+1)) (p : Packed q A n S)
    (ht : Ready q A (n+1) (insert n S) t) (fit : t ≤ (A n).d) :
    Packed q A (n+1) (insert n S) := by
  have sub : insert n S ⊆ range (n+1) :=
    insert_subset (mem_range.mpr (by omega)) (p.bounded.trans (range_mono (Nat.le_succ n)))
  refine ⟨sub,?_⟩
  intro a c ac cn
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ cn) with e|e
  · subst c
    have hd := (v.order a n ac (by omega)).trans (v.fits n (by omega))
    rw [finish_span sub,room_spec hq hd]
    exact (ht _ (by omega)).trans fit
  have he : span (insert n S) a c = span S a c := by
    rw [span,filter_insert,if_neg (by omega)]; rfl
  rw [he]; exact p.sections _ _ ac e

theorem projection (hq : 0 < q) (p : Play q A t₀ n b t z) (v : Valid A n) :
    ∃ S, Packed q A n S ∧ Ready q A n S t ∧ z = ∑ j ∈ S, (A j).w := by
  induction p with
  | start =>
    exact ⟨∅,⟨empty_subset _,fun a c _ cn => by omega⟩,fun a ha => by omega,by simp⟩
  | @skip n b t z h fit ih =>
    obtain ⟨S,p,s,e⟩ := ih (v.shorten (Nat.le_succ n))
    have u := ready_skip p.bounded s
    exact ⟨S,extend hq v p u fit,u,e⟩
  | @take n b t z h fit ih =>
    obtain ⟨S,p,s,e⟩ := ih (v.shorten (Nat.le_succ n))
    have u := ready_buy p.bounded s
    have fresh : n ∉ S := fun hn => Nat.lt_irrefl n (mem_range.mp (p.bounded hn))
    exact ⟨insert n S,extend_buy hq v p u fit,u,by rw [sum_insert fresh,e,add_comm]⟩


def chosen (S : Finset ℕ) (n : ℕ) := S.filter fun j => j < n
def clock (q : ℝ) (A : Input) (t₀ : ℝ) (S : Finset ℕ) : ℕ → ℝ
  | 0 => t₀
  | n+1 => max (clock q A t₀ S n) (A n).r + if n ∈ S then q else 0

theorem chosen_next (S : Finset ℕ) (n : ℕ) :
    chosen S (n+1) = if n ∈ S then insert n (chosen S n) else chosen S n := by
  split
  · rename_i hn
    ext j
    simp only [chosen,mem_filter,mem_insert]
    by_cases e : j=n
    · subst j; simp [hn]
    · simp [e,show j<n+1 ↔ j<n by omega]
  · rename_i hn
    ext j
    simp only [chosen,mem_filter]
    by_cases e : j=n
    · subst j; simp [hn]
    · simp [show j<n+1 ↔ j<n by omega]

theorem clock_le (h₀ : t₀ ≤ (A 0).r) (v : Valid A n)
    (ht : t₀ ≤ t) (h : Ready q A n (chosen S n) t) :
    clock q A t₀ S n ≤ t := by
  induction n generalizing t with
  | zero => exact ht
  | succ n ih =>
    let u := if n ∈ S then q else 0
    have sub : chosen S n ⊆ range n := fun _ hj => mem_range.mpr (mem_filter.mp hj).2
    have e (a : ℕ) (ha : a ≤ n) :
        (A a).r + ((after (chosen S n) a).card : ℝ)*q ≤ t-u := by
      have b := h a (by omega)
      rw [chosen_next] at b
      unfold u
      split
      · rename_i hs
        rw [if_pos hs] at b
        have fresh : n ∉ after (chosen S n) a :=
          fun d => Nat.lt_irrefl n (mem_range.mp (sub (mem_filter.mp d).1))
        have f : after (insert n (chosen S n)) a = insert n (after (chosen S n) a) := by
          rw [after,filter_insert,if_pos ha]; rfl
        rw [f,card_insert_of_notMem fresh] at b
        push_cast at b
        linarith
      · rename_i hs; rw [if_neg hs] at b; rwa [sub_zero]
    have hn := e n (le_refl _)
    rw [old_after sub,card_empty,Nat.cast_zero,zero_mul,add_zero] at hn
    have t0 := h₀.trans ((v.order 0 n (by omega) (by omega)).trans hn)
    rw [clock]
    exact le_sub_iff_add_le.mp
      (max_le (ih (v.shorten (Nat.le_succ n)) t0 (fun a ha => e a ha.le)) hn)

theorem packed_play (hq : 0 < q) (v : Valid A n) (p : Packed q A n S)
    (h₀ : t₀ ≤ (A 0).r) :
    ∃ b, Play q A t₀ n b (clock q A t₀ S n) (∑ j ∈ S, (A j).w) := by
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ b, Play q A t₀ m b (clock q A t₀ S m) (∑ j ∈ chosen S m, (A j).w) := by
    induction m with
    | zero =>
      exact ⟨[],by simpa [chosen,clock] using Play.start (q:=q) (A:=A) (t₀:=t₀)⟩
    | succ m ih =>
      obtain ⟨b,hb⟩ := ih (by omega)
      have hd := (v.order 0 m (by omega) (by omega)).trans (v.fits m (by omega))
      have fit : clock q A t₀ S (m+1) ≤ (A m).d := by
        apply clock_le h₀ (v.shorten hm) (h₀.trans hd)
        intro a ha
        have e : after (chosen S (m+1)) a = span S a m := by
          ext j; simp [after,chosen,span,Nat.lt_succ_iff,and_assoc,and_comm]
        rw [e]
        have d := (v.order a m (by omega) (by omega)).trans (v.fits m (by omega))
        exact (room_spec hq d _).mp (p.sections a m (by omega) (by omega))
      rw [chosen_next,clock]
      rw [clock] at fit
      by_cases e : m ∈ S
      · rw [if_pos e,if_pos e,sum_insert (by simp [chosen]),add_comm (A m).w]
        rw [if_pos e] at fit
        exact ⟨_,Play.take hb fit⟩
      · rw [if_neg e,if_neg e,add_zero]
        rw [if_neg e,add_zero] at fit
        exact ⟨_,Play.skip hb fit⟩
  have done : chosen S n = S := filter_true_of_mem (fun _ hj => mem_range.mp (p.bounded hj))
  simpa only [done] using aux n (le_refl _)

end Charge
