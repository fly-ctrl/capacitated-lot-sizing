import Execution

/-! A second proof of the perturbation theorem. Every optimizer for the
    integer bonus weights maximizes true weight and simultaneously maximizes
    all prefix counts. No assumption about a tree basis is used. -/

namespace TieBreaking
set_option autoImplicit false

open OptimalSelections
open AgreeableMachines
open MachineBridge
open AnyOrder

variable {n m q : Nat} {E : Graph} {p z w t : ZVec}

def bonus (n : Nat) (w : ZVec) : ZVec :=
  fun i => ((n:Int)+1)*w i + ((n:Int) - i)

def area (z : ZVec) : Nat → Int
  | 0 => 0
  | i+1 => area z i + (z (i+1)-z 0)

theorem bonus_score (n k : Nat) (z w : ZVec) :
    score (bonus n w) z k = ((n:Int)+1) * score w z k + area z k +
       ((n:Int)-k)*(z k-z 0) := by
  induction k with
  | zero => simp [score,area]
  | succ k ih =>
    rw [score,ih,score,area]
    simp only [bonus,Int.add_mul,Int.mul_add,Int.mul_assoc,Int.sub_mul,
               Int.mul_sub,Int.natCast_add,Int.natCast_one,Int.one_mul]
    omega

theorem score_shift (n : Nat) (w p : ZVec) (c : Int) :
    score w (fun i => p i+c) n = score w p n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [score,score,ih,show p (k+1)+c-(p k+c)=p (k+1)-p k by omega]

theorem score_delta (n : Nat) (w p z : ZVec) :
    score w (plus p z) n = score w p n + score w z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [score,ih,plus,Int.mul_sub,Int.mul_add]
    omega

theorem score_minus (n : Nat) (w p z : ZVec) :
    score w (diff p z) n = score w p n - score w z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [score,ih,diff,Int.mul_sub]
    omega

theorem translate (h : Feasible E p) (c : Int) : Feasible E (fun i => p i + c) := by
  intro i j d e
  have := h i j d e
  dsimp only
  omega

theorem area_lower (t : ZVec) (bits : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (n : Nat) :
    -(n:Int) ≤ area t n := by
  induction n with
  | zero => simp [area]
  | succ k ih =>
    have := bits 0
    have := bits (k+1)
    rw [area]
    omega

theorem area_dominates (t : ZVec) (bits : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (h : t 0 = 0)
    (n : Nat) : ∀ i, i ≤ n → t i ≤ area t n := by
  induction n with
  | zero =>
    intro i hi
    have : i=0 := by omega
    subst i
    simp [area,h]
  | succ k ih =>
    intro i hi
    rw [area]
    have := bits (k+1)
    have := ih 0 (by omega)
    by_cases eq : i=k+1
    · subst i
      omega
    · have := ih i (by omega)
      omega

def step (p z : ZVec) : ZVec := fun i => if p i < z i then 1 else 0

theorem step_bits (p z : ZVec) (i : Nat) : 0 ≤ step p z i ∧ step p z i ≤ 1 := by
  unfold step
  split <;> omega

theorem move (hp : Feasible E p) (hz : Feasible E z) :
    Feasible E (plus p (step p z)) ∧ Feasible E (diff z (step p z)) := by
  constructor <;> intro i j c e
  all_goals
    have := hp _ _ _ e
    have := hz _ _ _ e
    simp only [plus,diff,step]
    split <;> split <;> omega

theorem step_gain (opt : Optimal n E (bonus n w) p) (hz : Feasible E z) :
    ((n:Int)+1)*score w (step p z) n + area (step p z) n ≤ 0 := by
  have h := opt.2 _ (move opt.1 hz).1
  rw [score_delta] at h
  have e := bonus_score n n (step p z) w
  rw [Int.sub_self,Int.zero_mul] at e
  omega


theorem no_positive_step (opt : Optimal n E (bonus n w) p) (hz : Feasible E z) :
    score w (step p z) n ≤ 0 := by
  have := step_gain opt hz
  have := area_lower _ (step_bits p z) n
  by_cases le : score w (step p z) n ≤ 0
  · exact le
  · have h := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ score w (step p z) n)
        (by omega : 0 ≤ (n:Int)+1)
    rw [Int.mul_one] at h
    omega

theorem score_same (n : Nat) (w p z : ZVec) (eq : ∀ i, i ≤ n → p i = z i) :
    score w p n = score w z n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [score,score,ih (fun i hi => eq i (by omega)),eq k (by omega),eq (k+1) (by omega)]

theorem bounded (n : Nat) (p z : ZVec) :
    ∃ k : Nat, ∀ i, i ≤ n → -(k:Int) ≤ z i - p i ∧ z i - p i ≤ (k:Int) := by
  induction n with
  | zero =>
    refine ⟨(z 0-p 0).natAbs,?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    omega
  | succ k ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c+(z (k+1)-p (k+1)).natAbs,?_⟩
    intro i hi
    by_cases eq : i=k+1
    · subst i
      omega
    · have := h i (by omega)
      omega

theorem shrink (opt : Optimal n E (bonus n w) p) (k : Nat) (hz : Feasible E z)
    (gap : ∀ i, i ≤ n → p i ≤ z i ∧ z i ≤ p i + (k:Int)) :
    score w z n ≤ score w p n := by
  induction k generalizing z with
  | zero =>
    have same := score_same n w z p (fun i hi => by have := gap i hi; omega)
    exact Int.le_of_eq same
  | succ k ih =>
    have next := (move opt.1 hz).2
    have closer : ∀ i, i ≤ n →
        p i ≤ diff z (step p z) i ∧ diff z (step p z) i ≤ p i + (k:Int) := by
      intro i hi
      have := gap i hi
      unfold diff step
      split <;> omega
    have a := ih next closer
    have b := no_positive_step opt hz
    rw [score_minus] at a
    omega

theorem unperturbed (opt : Optimal n E (bonus n w) p) : Optimal n E w p := by
  refine ⟨opt.1,?_⟩
  intro u hu
  obtain ⟨k,hk⟩ := bounded n p u
  have gap : ∀ i, i ≤ n → p i ≤ u i + k ∧ u i + k ≤ p i + ((k+k : Nat) : Int) := by
    intro i hi
    have := hk i hi
    omega
  have h := shrink opt (k+k) (translate hu k) gap
  rwa [score_shift] at h

theorem greatest (opt : Optimal n E (bonus n w) p) (other : Optimal n E w z) :
    ∀ i, i ≤ n → z i - z 0 ≤ p i - p 0 := by
  let u : ZVec := fun i => z i + (p 0 - z 0)
  have fu : Feasible E u := translate other.1 _
  have trueOpt := unperturbed opt
  have t := trueOpt.2 _ (move opt.1 fu).2
  have s := other.2 _ trueOpt.1
  rw [score_minus] at t
  have eq : score w u n = score w z n := score_shift _ _ _ _
  have lower : 0 ≤ score w (step p u) n := by omega
  have g := Int.mul_le_mul_of_nonneg_left lower (by omega : 0 ≤ (n:Int)+1)
  rw [Int.mul_zero] at g
  have z₀ : step p u 0 = 0 := by
    unfold step u
    split <;> omega
  have b := step_gain opt fu
  intro i hi
  have d := area_dominates _ (step_bits p u) z₀ n i hi
  have h : step p u i ≤ 0 := by omega
  unfold step u at h
  split at h <;> omega

theorem perturbed_certificate {r d wt : NVec} {f : List Arc}
    (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d)
    (h : Certificate n (Bounds n m q r d) (bonus n (lift wt)) p f) :
    Global n m q r d wt (suffix n p) ∧
    ∀ s, Global n m q r d wt s → ∀ i, i ≤ n → (s 0 : Int)-s i ≤ p i-p 0 := by
  have opt := (certificate_optimal h).1
  refine ⟨(global_iff hq agree).mpr
    (winner_of_optimum hm hq (proper agree) (unperturbed opt)),?_⟩
  intro s win i hi
  have b := greatest opt
    (optimum_of_winner hm hq (proper agree) ((global_iff hq agree).mp win)) i hi
  unfold negative at b
  omega

#print axioms bonus_score
#print axioms move
#print axioms step_gain
#print axioms no_positive_step
#print axioms bounded
#print axioms shrink
#print axioms unperturbed
#print axioms greatest
#print axioms perturbed_certificate

end TieBreaking
