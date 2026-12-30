import Charge.Sections

/-! Verification and generation of an exact, linear-size weighted cover.
Long intervals use their clock bound. Singletons use the choice bound 1. -/
set_option autoImplicit false
noncomputable section
namespace Charge
open Finset

structure Interval where
  a : ℕ
  c : ℕ
  price : ℝ

def Interval.good (n : ℕ) (u : Interval) :=
  u.a ≤ u.c ∧ u.c < n ∧ 0 < u.price

def Interval.fee (q : ℝ) (A : Input) (u : Interval) :=
  u.price * (room q A u.a u.c : ℝ)
def Interval.pays (j : ℕ) (u : Interval) :=
  if u.a ≤ j ∧ j ≤ u.c then u.price else 0

structure Cover where
  lines : List Interval
  supplement : ℕ → ℝ

def charge (q : ℝ) (A : Input) (n : ℕ) (B : Cover) :=
  (B.lines.map (Interval.fee q A)).sum + ∑ j ∈ range n, B.supplement j

def Covers (A : Input) (n : ℕ) (B : Cover) :=
  (∀ u ∈ B.lines, u.good n) ∧ (∀ j, 0 ≤ B.supplement j) ∧
  ∀ j, j < n → (A j).w ≤ (B.lines.map (Interval.pays j)).sum + B.supplement j

variable {q t₀ t z : ℝ} {A : Input} {S : Finset ℕ} {n : ℕ} {b : List Bool}
  {B : Cover} {L : Bag}

theorem charge_line (p : Packed q A n S) (u : Interval) (h : u.good n) :
    ∑ j ∈ S, Interval.pays j u ≤ Interval.fee q A u := by
  simp only [Interval.pays,Interval.fee,← sum_filter,sum_const,nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.sections _ _ h.1 h.2.1)) h.2.2.le

theorem line_sum (p : Packed q A n S) (ls : List Interval) (h : ∀ u ∈ ls, u.good n) :
    ∑ j ∈ S, (ls.map (Interval.pays j)).sum ≤ (ls.map (Interval.fee q A)).sum := by
  induction ls with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib]
    exact add_le_add (charge_line p u (h u List.mem_cons_self))
      (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem weak (p : Packed q A n S) (h : Covers A n B) :
    ∑ j ∈ S, (A j).w ≤ charge q A n B := by
  refine (sum_le_sum fun j hj => h.2.2 j (mem_range.mp (p.bounded hj))).trans ?_
  rw [sum_add_distrib]
  exact add_le_add (line_sum p B.lines h.1)
    (sum_le_sum_of_subset_of_nonneg p.bounded fun j _ _ => h.2.1 j)

theorem verify (hq : 0 < q) (v : Valid A n) (h : Covers A n B)
    (p : Play q A t₀ n b t z) : z ≤ charge q A n B := by
  obtain ⟨S,k,_,rfl⟩ := projection hq p v
  exact weak k h

def toLine (u : Token) : Option Interval :=
  u.p.c.map fun c => ⟨u.p.a,c,u.z⟩
def lines (L : Bag) := L.filterMap toLine
def extra (A : Input) (L : Bag) (j : ℕ) :=
  max 0 ((A j).w - ((lines L).map (Interval.pays j)).sum)
def extract (A : Input) (L : Bag) : Cover := ⟨lines L,extra A L⟩

theorem fee_amount (q : ℝ) (A : Input) (L : Bag) :
    ((lines L).map (Interval.fee q A)).sum = amount L (fun p => rent q A p) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    unfold lines at *
    cases h : t.p.c <;>
      simp [toLine,Interval.fee,rent,h,ih]

theorem pays_amount (j : ℕ) (L : Bag) :
    ((lines L).map (Interval.pays j)).sum = amount L (base j) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    unfold lines at *
    cases h : t.p.c with
    | none =>
      have e : ¬inside t.p j := by simp [inside,h]
      simp [toLine,h,ih,base,e]
    | some c =>
      by_cases z : t.p.a ≤ j ∧ j ≤ c
      · have e : inside t.p j := by simp [inside,h,z]
        simp [toLine,h,ih,base,e,Interval.pays,z]
      · have e : ¬inside t.p j := by simp [inside,h,z]
        simp [toLine,h,ih,base,e,Interval.pays,z]

theorem extract_ok (h : Legal q A n L) (hp : Pos L) : Covers A n (extract A L) := by
  refine ⟨?_,fun j => le_max_left ..,?_⟩
  · intro u hu
    obtain ⟨t,ht,e⟩ := List.mem_filterMap.mp hu
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨a,b⟩ := (h t ht).last c hc
    exact ⟨a,b,hp t ht⟩
  · intro j _
    simp only [extract,extra]
    exact sub_le_iff_le_add'.mp (le_max_right ..)

theorem pending_count (n : ℕ) (p : Site) :
    ∑ j ∈ range n, pending j p ≤ (p.tail.length : ℝ) := by
  simp only [pending,sum_boole]
  apply Nat.cast_le.mpr
  have sub : (range n).filter (fun j => j ∈ p.tail) ⊆ p.tail.toFinset := by
    intro j hj; exact List.mem_toFinset.mpr (mem_filter.mp hj).2
  exact (card_le_card sub).trans (List.toFinset_card_le p.tail)

theorem pending_sum (n : ℕ) (h : Pos L) :
    ∑ j ∈ range n, amount L (pending j) ≤ amount L (fun p => p.tail.length) := by
  induction L with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨a,b⟩ := (pos_cons ..).mp h
    simp only [amt_cons,sum_add_distrib,← mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (pending_count n _) a.le) (ih b)


theorem extra_le (h : Pos L) (j : ℕ) (s : (A j).w ≤ amount L (share j)) :
    extra A L j ≤ amount L (pending j) := by
  rw [extra,pays_amount]
  apply max_le
  · exact amt_pos h (fun t _ => by simp only [pending]; split <;> simp)
  · unfold share at s
    rw [amt_add] at s
    linarith

theorem price_le (hq : 0 < q) (v : Valid A n) :
    charge q A n (extract A (run q A n).labels) ≤ total q A n := by
  let L := (run q A n).labels
  have hp : Pos L := run_pos q v
  have hs : Legal q A n L := run_legal hq v
  have small : ∑ j ∈ range n, extra A L j ≤ amount L (fun p => p.tail.length) :=
    (sum_le_sum fun j hj =>
      extra_le hp j (run_share hq v j (mem_range.mp hj))).trans (pending_sum n hp)
  have e : amount L Site.k = amount L (fun p => (rent q A p : ℝ) + p.tail.length) :=
    amt_congr fun t ht => (hs t ht).balance
  rw [amt_add] at e
  change ((lines L).map (Interval.fee q A)).sum + ∑ j ∈ range n, extra A L j ≤ amount L Site.k
  rw [fee_amount,e]
  gcongr

def certificate (q : ℝ) (A : Input) (n : ℕ) := extract A (run q A n).labels

theorem certificate_ok (hq : 0 < q) (v : Valid A n) :
    Covers A n (certificate q A n) ∧ (certificate q A n).lines.length + n ≤ 2*n := by
  refine ⟨extract_ok (run_legal hq v) (run_pos q v),?_⟩
  have h := (List.length_filterMap_le toLine _).trans (linear q v).1
  simp only [certificate,extract,lines]
  omega

/-- Simultaneous output. Equality to a verifiable cover is independent of
any choice of a maximum-weight subset. No maximum-flow oracle occurs. -/
theorem certified (hq : 0 < q) (h₀ : t₀ ≤ (A 0).r) (v : Valid A (n+1)) :
    let V := total q A (n+1)
    let R := run q A (n+1)
    let B := certificate q A (n+1)
    (∃ t, Play q A t₀ (n+1) (back q R.trace (A n).d) t V) ∧
    Covers A (n+1) B ∧ B.lines.length + (n+1) ≤ 2*(n+1) ∧
    charge q A (n+1) B = V ∧
    (∀ b t z, Play q A t₀ (n+1) b t z → z ≤ V) := by
  obtain ⟨h,ub⟩ := exact hq h₀ v
  obtain ⟨k,l⟩ := certificate_ok hq v
  obtain ⟨t,play⟩ := h
  exact ⟨⟨t,play⟩,k,l,le_antisymm (price_le hq v) (verify hq v k play),ub⟩

end Charge
