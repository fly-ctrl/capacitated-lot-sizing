import Machines
import Face

/-! Direct bridge from projected flow certificates to winning ordered
    assignments for natural times and weights. All job indices are zero-based. -/

namespace MachineBridge
set_option autoImplicit false

open AgreeableMachines
open OptimalSelections

abbrev NVec := AgreeableMachines.Vec
abbrev ZVec := OptimalSelections.Vec

def cap (m q : Nat) (r d : NVec) (a b : Nat) : Nat :=
  ((d (b-1)-r a)/q)*m

inductive Bounds (n m q : Nat) (r d : NVec) : Graph where
  | adj {i : Nat} : i < n → Bounds n m q r d i (i+1) 1
  | back {i : Nat} : i < n → Bounds n m q r d (i+1) i 0
  | block {i j : Nat} : i < j → j ≤ n →
      Bounds n m q r d i j (cap m q r d i j)

variable {n m q : Nat} {r d s w : NVec} {p : ZVec} {f : List Arc}

theorem bounds_grid : Grid n (Bounds n m q r d) := by
  constructor
  · intro i j c e
    cases e <;> omega
  · exact fun _ hi => ⟨1,.adj hi⟩
  · exact fun _ hi => ⟨0,.back hi⟩

def suffix (n : Nat) (p : ZVec) : NVec := fun i => (p n - p i).toNat

def negative (s : NVec) : ZVec := fun i => -(s i : Int)

def lift (w : NVec) : ZVec := fun i => (w i : Int)

def Realized (n m q : Nat) (r d s : NVec) : Prop :=
  Assignment n m q r d (fun _ => d (n-1)) s

theorem nondecreasing {i j : Nat} (hp : Feasible (Bounds n m q r d) p)
    (ij : i ≤ j) (jn : j ≤ n) : p i ≤ p j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Int.le_refl _
  | succ k ih =>
    by_cases h : i = k+1
    · subst i
      exact Int.le_refl _
    · have a := hp (k+1) k 0 (.back (by omega))
      have b := ih (by omega) (by omega)
      omega

theorem suffix_cut (hp : Feasible (Bounds n m q r d) p)
    (a b : Nat) (ha : a ≤ n) (hb : b ≤ n) :
    (suffix n p a : Int) - suffix n p b = p b - p a := by
  have := nondecreasing hp ha (Nat.le_refl n)
  have := nondecreasing hp hb (Nat.le_refl n)
  unfold suffix
  omega

theorem schedule_of_graph (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (hp : Feasible (Bounds n m q r d) p) : Realized n m q r d (suffix n p) := by
  apply (ordinary_iff hm hq hd).mpr
  refine ⟨⟨by simp [suffix],?_⟩,?_⟩
  · intro i hi
    have := hp _ _ _ (.back hi)
    have := hp _ _ _ (.adj hi)
    have := suffix_cut hp i (i+1) (by omega) hi
    omega
  · intro a b hab hb
    have c := hp _ _ _ (.block hab hb)
    have := suffix_cut hp a b (by omega) hb
    unfold cap at c
    omega

theorem graph_of_schedule (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (hs : Realized n m q r d s) : Feasible (Bounds n m q r d) (negative s) := by
  obtain ⟨bits,win⟩ := (ordinary_iff hm hq hd).mp hs
  intro a b c e
  unfold negative
  cases e with
  | adj h => have := bits.2 _ h
             omega
  | back h => have := bits.2 _ h
              omega
  | block h k => have := win _ _ h k
                 unfold cap
                 omega

theorem score_exact {s : NVec} {p : ZVec} {k : Nat}
    (h : ∀ i, i < k → p (i+1)-p i = ((s i - s (i+1) : Nat) : Int)) (w : NVec) :
    score (lift w) p k = (reward w s k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (fun i hi => h i (by omega))
    unfold reward at e ⊢
    rw [score,total,e,h k (by omega)]
    simp [lift]

theorem score_suffix (hp : Feasible (Bounds n m q r d) p) (w : NVec) :
    score (lift w) p n = (reward w (suffix n p) n : Int) := by
  apply score_exact
  intro i hi
  have := suffix_cut hp i (i+1) (by omega) hi
  have := hp _ _ _ (.back hi)
  omega

theorem score_bits (hs : Bits n s) (w : NVec) :
    score (lift w) (negative s) n = (reward w s n : Int) := by
  apply score_exact
  intro i hi
  unfold negative
  have := hs.2 i hi
  omega

def Wins (n m q : Nat) (r d w s : NVec) : Prop :=
  Realized n m q r d s ∧ ∀ t, Realized n m q r d t → reward w t n ≤ reward w s n

theorem winner_of_optimum (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (opt : Optimal n (Bounds n m q r d) (lift w) p) :
    Wins n m q r d w (suffix n p) := by
  refine ⟨schedule_of_graph hm hq hd opt.1, ?_⟩
  intro t ht
  have b := opt.2 _ (graph_of_schedule hm hq hd ht)
  rw [score_bits ht.1, score_suffix opt.1] at b
  omega

theorem optimum_of_winner (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (win : Wins n m q r d w s) : Optimal n (Bounds n m q r d) (lift w) (negative s) := by
  refine ⟨graph_of_schedule hm hq hd win.1,?_⟩
  intro z hz
  have := win.2 _ (schedule_of_graph hm hq hd hz)
  rw [score_bits win.1.1, score_suffix hz]
  omega

theorem certified_schedule (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    Wins n m q r d w (suffix n p) ∧
    (reward w (suffix n p) n : Int) = expense f := by
  obtain ⟨opt,eq⟩ := certificate_optimal h
  rw [score_suffix opt.1] at eq
  exact ⟨winner_of_optimum hm hq hd opt,eq⟩

theorem status {i : Nat} (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d) (hi : i < n)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    (∀ t, Wins n m q r d w t → (t i : Int) - t (i+1) = p (i+1) - p i) ↔
    (ZeroReach (slack (Bounds n m q r d) p f) i (i+1) ∧
     ZeroReach (slack (Bounds n m q r d) p f) (i+1) i) := by
  rw [← fixed_iff h]
  constructor
  · intro same z hz
    have := same _ (winner_of_optimum hm hq hd hz)
    have := suffix_cut hz.1 i (i+1) (by omega) hi
    omega
  · intro same t ht
    have b := same _ (optimum_of_winner hm hq hd ht)
    unfold negative at b
    omega

theorem winning_ranges {a : Nat} (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d) (ha : a ≤ n)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    ∃ D R : ZVec,
      Wins n m q r d w (suffix n (plus p D)) ∧
      Wins n m q r d w (suffix n (plus p (negate R))) ∧ D a = 0 ∧ R a = 0 ∧
      ∀ b, b ≤ n →
        Shortest (slack (Bounds n m q r d) p f) a b (D b) ∧
        Shortest (reverse (slack (Bounds n m q r d) p f)) a b (R b) ∧
        ∀ t : Int, ((∃ s, Wins n m q r d w s ∧ (s a : Int) - s b = t) ↔
            (p b - p a - R b ≤ t ∧ t ≤ p b - p a + D b)) := by
  obtain ⟨D,R,dist,up,down,d₀,r₀,iff⟩ := all_ranges h bounds_grid ha
  refine ⟨D,R,winner_of_optimum hm hq hd up,winner_of_optimum hm hq hd down,d₀,r₀,?_⟩
  intro b hb
  refine ⟨(dist b hb).1,(dist b hb).2,?_⟩
  intro t
  rw [← iff b hb t]
  constructor
  · rintro ⟨s,hs,eq⟩
    refine ⟨negative s,optimum_of_winner hm hq hd hs,?_⟩
    unfold negative
    omega
  · rintro ⟨z,hz,eq⟩
    refine ⟨_,winner_of_optimum hm hq hd hz,?_⟩
    have := suffix_cut hz.1 a b ha hb
    omega

#print axioms bounds_grid
#print axioms schedule_of_graph
#print axioms graph_of_schedule
#print axioms score_suffix
#print axioms winner_of_optimum
#print axioms optimum_of_winner
#print axioms certified_schedule
#print axioms status
#print axioms winning_ranges

end MachineBridge
