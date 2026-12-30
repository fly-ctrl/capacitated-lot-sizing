import Std

/-! A certificate theorem for projected integer difference graphs.

    The vertices of interest are 0,...,n. Graph E is the uncompressed
    relation of all upper bounds. Flow is given as a list of positive arcs.
    Balance is stated across all prefix cuts, the exact job-weight condition
    used in the paper. Potentials are considered up to common translation. -/

namespace OptimalSelections
set_option autoImplicit false
abbrev Vec := Nat → Int
abbrev Graph := Nat → Nat → Int → Prop

def Feasible (E : Graph) (p : Vec) : Prop :=
  ∀ a b c, E a b c → p b - p a ≤ c

def score (w p : Vec) : Nat → Int
  | 0 => 0
  | k+1 => score w p k + w k * (p (k+1) - p k)

def Optimal (n : Nat) (E : Graph) (w p : Vec) : Prop :=
  Feasible E p ∧ ∀ z, Feasible E z → score w z n ≤ score w p n

structure Arc where
  u : Nat
  v : Nat
  cost : Int
  flow : Int

def Supported (n : Nat) (E : Graph) (f : List Arc) : Prop :=
  ∀ e, e ∈ f → e.u ≤ n ∧ e.v ≤ n ∧ E e.u e.v e.cost ∧ 0 < e.flow

def Tight (p : Vec) (f : List Arc) : Prop :=
  ∀ e, e ∈ f → p e.v - p e.u = e.cost

def level (u : Nat) (a : Int) : Vec := fun i => if u ≤ i then a else 0

def cross (e : Arc) : Vec :=
  fun i => level e.u e.flow i - level e.v e.flow i

def balances : List Arc → Vec
  | [] => fun _ => 0
  | e::f => fun i => cross e i + balances f i

def expense : List Arc → Int
  | [] => 0
  | e::f => e.flow*e.cost + expense f

def direct (p : Vec) : List Arc → Int
  | [] => 0
  | e::f => e.flow*(p e.v - p e.u) + direct p f

theorem level_score (u n : Nat) (x : Int) (p : Vec) :
    score (level u x) p n = x * (p n - p (min n u)) := by
  induction n with
  | zero => simp [score]
  | succ k ih =>
    rw [score, ih, level]
    by_cases h : u ≤ k
    · rw [if_pos h, Nat.min_eq_right h, Nat.min_eq_right (by omega : u ≤ k+1)]
      simp only [Int.mul_sub]
      omega
    · rw [if_neg h, Nat.min_eq_left (by omega : k ≤ u),
         Nat.min_eq_left (by omega : k+1 ≤ u)]
      simp

theorem score_add (n : Nat) (p x y : Vec) :
    score (fun i => x i + y i) p n = score x p n + score y p n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [score, ih, Int.add_mul]
    omega

theorem score_sub (n : Nat) (p x y : Vec) :
    score (fun i => x i - y i) p n = score x p n - score y p n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [score, ih, Int.sub_mul]
    omega

theorem score_cross (n : Nat) (p : Vec) (e : Arc) (a : e.u ≤ n) (b : e.v ≤ n) :
    score (cross e) p n = e.flow * (p e.v - p e.u) := by
  unfold cross
  rw [score_sub,level_score,level_score,Nat.min_eq_right a,Nat.min_eq_right b]
  simp only [Int.mul_sub]
  omega

theorem score_congr {w x : Vec} {n : Nat} (h : ∀ i, i < n → w i = x i) (p : Vec) :
    score w p n = score x p n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [score, score, ih (fun i hi => h i (by omega)),h k (by omega)]

theorem score_flow {f : List Arc} {n : Nat} {E : Graph}
    (h : Supported n E f) (p : Vec) : score (balances f) p n = direct p f := by
  induction f with
  | nil =>
    have z : ∀ k, score (fun _ => 0) p k = 0 := by
      intro k
      induction k <;> simp_all [score]
    exact z n
  | cons e f ih =>
    have he := h e (by simp)
    have hf : Supported n E f := fun a ha => h a (List.mem_cons_of_mem _ ha)
    rw [balances, score_add, score_cross _ _ _ he.1 he.2.1, ih hf,direct]

theorem direct_bound {f : List Arc} {n : Nat} {E : Graph} {p : Vec}
    (h : Supported n E f) (hp : Feasible E p) :
    direct p f ≤ expense f ∧ (direct p f = expense f ↔ Tight p f) := by
  induction f with
  | nil => simp [direct,expense,Tight]
  | cons e f ih =>
    obtain ⟨_,_,he,pos⟩ := h e (by simp)
    obtain ⟨lo,hit⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have le := hp _ _ _ he
    have cost := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt pos)
    rw [direct,expense]
    refine ⟨by omega,?_⟩
    constructor
    · intro eq a mem
      rcases List.mem_cons.mp mem with rfl|tail
      · by_cases same : p a.v - p a.u = a.cost
        · exact same
        · have := Int.mul_lt_mul_of_pos_left (by omega : p a.v-p a.u < a.cost) pos
          omega
      · exact hit.mp (by omega) a tail
    · intro t
      rw [t e (by simp),hit.mpr (fun a ha => t a (List.mem_cons_of_mem _ ha))]

def Balanced (n : Nat) (w : Vec) (f : List Arc) : Prop :=
  ∀ i, i < n → w i = balances f i

structure Certificate (n : Nat) (E : Graph) (w p : Vec) (f : List Arc) : Prop where
  feasible : Feasible E p
  support : Supported n E f
  balance : Balanced n w f
  tight : Tight p f

def slack (E : Graph) (p : Vec) (f : List Arc) : Graph :=
  fun u v c => (∃ d, E u v d ∧ c = d + p u - p v) ∨
               (c = 0 ∧ ∃ e, e ∈ f ∧ u = e.v ∧ v = e.u)

def Nonnegative (H : Graph) : Prop := ∀ a b c, H a b c → 0 ≤ c

def plus (p z : Vec) : Vec := fun i => p i + z i
def diff (x p : Vec) : Vec := fun i => x i - p i

variable {n : Nat} {E : Graph} {w p x z : Vec} {f : List Arc}

theorem weak_bound (h : Supported n E f) (b : Balanced n w f) (ok : Feasible E x) :
    score w x n ≤ expense f ∧ (score w x n = expense f ↔ Tight x f) := by
  rw [score_congr b x,score_flow h]
  exact direct_bound h ok

theorem certificate_optimal (h : Certificate n E w p f) :
    Optimal n E w p ∧ score w p n = expense f := by
  have eq := (weak_bound h.support h.balance h.feasible).2.mpr h.tight
  refine ⟨⟨h.feasible, ?_⟩,eq⟩
  intro t ht
  rw [eq]
  exact (weak_bound h.support h.balance ht).1

theorem face_iff (h : Certificate n E w p f) :
    Optimal n E w x ↔ Feasible E x ∧ Tight x f := by
  obtain ⟨hp,eq⟩ := certificate_optimal h
  constructor
  · intro hx
    have a := hx.2 _ hp.1
    have b := hp.2 _ hx.1
    exact ⟨hx.1, (weak_bound h.support h.balance hx.1).2.mp (by omega)⟩
  · rintro ⟨ok,t⟩
    exact (certificate_optimal ⟨ok,h.support,h.balance,t⟩).1

theorem slack_nonneg (hp : Feasible E p) : Nonnegative (slack E p f) := by
  intro a b c edge
  rcases edge with ⟨d,hd,eq⟩|⟨z,_⟩
  · have := hp a b d hd
    omega
  · omega

theorem face_slack (h : Certificate n E w p f) :
    Optimal n E w x ↔ Feasible (slack E p f) (diff x p) := by
  rw [face_iff h]
  constructor
  · rintro ⟨ok,t⟩ u v c e
    unfold diff
    rcases e with ⟨d,hd,eq⟩|⟨z,a,ha,rfl,rfl⟩
    · have := ok u v d hd
      omega
    · have := t a ha
      have := h.tight a ha
      omega
  · intro r
    have ok : Feasible E x := by
      intro u v c e
      have b := r u v _ (Or.inl ⟨c,e,rfl⟩)
      unfold diff at b
      omega
    refine ⟨ok,?_⟩
    intro e he
    have b := r e.v e.u 0 (Or.inr ⟨rfl,e,he,rfl,rfl⟩)
    unfold diff at b
    have := h.tight e he
    have := ok _ _ _ (h.support _ he).2.2.1
    omega

theorem optimal_shift (h : Certificate n E w p f) (hz : Feasible (slack E p f) z) :
    Optimal n E w (plus p z) := by
  apply (face_slack h).mpr
  have e : diff (plus p z) p = z := by
    funext i
    unfold diff plus
    omega
  rw [e]
  exact hz

inductive ZeroReach (H : Graph) (a : Nat) : Nat → Prop
  | self : ZeroReach H a a
  | step {u v : Nat} : ZeroReach H a u → H u v 0 → ZeroReach H a v

theorem reach_le {H : Graph} {a b : Nat} (ok : Feasible H z) (r : ZeroReach H a b) :
    z b ≤ z a := by
  induction r with
  | self => exact Int.le_refl _
  | step _ e ih =>
    have := ok _ _ _ e
    omega

theorem flip_witness {a b : Nat} (h : Certificate n E w p f)
    (no : ¬ ZeroReach (slack E p f) a b) :
    ∃ t, Optimal n E w t ∧ t b - t a = p b - p a + 1 := by
  classical
  let H := slack E p f
  let y : Vec := fun i => if ZeroReach H a i then -1 else 0
  have ok : Feasible H y := by
    intro i j c e
    have pos := slack_nonneg h.feasible i j c e
    unfold y
    split <;> split
    all_goals try omega
    by_cases h0 : c = 0
    · subst c
      apply False.elim
      exact (by assumption : ¬ ZeroReach H a j) (ZeroReach.step (by assumption) e)
    · omega
  refine ⟨plus p y, optimal_shift h ok,?_⟩
  have yes : ZeroReach H a a := .self
  unfold plus y
  rw [if_neg no,if_pos yes]
  omega

theorem fixed_iff {a b : Nat} (h : Certificate n E w p f) :
    (∀ t, Optimal n E w t → t b - t a = p b - p a) ↔
      ZeroReach (slack E p f) a b ∧ ZeroReach (slack E p f) b a := by
  constructor
  · intro same
    constructor
    · apply Classical.byContradiction
      intro no
      obtain ⟨t,ht,e⟩ := flip_witness h no
      have := same _ ht
      omega
    · apply Classical.byContradiction
      intro no
      obtain ⟨t,ht,e⟩ := flip_witness h no
      have := same _ ht
      omega
  · rintro ⟨ab,ba⟩ t ht
    have ok := (face_slack h).mp ht
    have v := reach_le ok ab
    have u := reach_le ok ba
    unfold diff at v u
    omega

structure Grid (n : Nat) (H : Graph) : Prop where
  valid : ∀ i j c, H i j c → i ≤ n ∧ j ≤ n
  next : ∀ i, i < n → ∃ c, H i (i+1) c
  prev : ∀ i, i < n → ∃ c, H (i+1) i c

theorem slack_grid (h : Certificate n E w p f) (g : Grid n E) :
    Grid n (slack E p f) := by
  constructor
  · intro i j c edge
    rcases edge with ⟨d,e,_⟩|⟨_,e,mem,rfl,rfl⟩
    · exact g.valid _ _ _ e
    · have := h.support _ mem
      exact ⟨this.2.1,this.1⟩
  · intro i hi
    obtain ⟨c,e⟩ := g.next i hi
    exact ⟨_,Or.inl ⟨_,e,rfl⟩⟩
  · intro i hi
    obtain ⟨c,e⟩ := g.prev i hi
    exact ⟨_,Or.inl ⟨_,e,rfl⟩⟩

inductive Walk (H : Graph) (a : Nat) : Nat → Int → Prop
  | here : Walk H a a 0
  | step {u v : Nat} {s c : Int} : Walk H a u s → H u v c → Walk H a v (s+c)

variable {H : Graph} {a b : Nat}

theorem walk_pos {c : Int} (nn : Nonnegative H) (r : Walk H a b c) : 0 ≤ c := by
  induction r with
  | here => exact Int.le_refl _
  | step _ e ih =>
    have := nn _ _ _ e
    omega

theorem walk_limit {c : Int} (hz : Feasible H z) (r : Walk H a b c) :
    z b - z a ≤ c := by
  induction r with
  | here => omega
  | step _ e ih =>
    have := hz _ _ _ e
    omega

theorem walk_append {u : Nat} {s t : Int} (p₁ : Walk H a u s) (p₂ : Walk H u b t) :
    Walk H a b (s+t) := by
  induction p₂ with
  | here => simpa only [Int.add_zero] using p₁
  | step _ e ih =>
    rw [← Int.add_assoc]
    exact Walk.step ih e

theorem walk_exists (g : Grid n H) (ha : a ≤ n) (hb : b ≤ n) :
    ∃ s, Walk H a b s := by
  by_cases order : a ≤ b
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
    induction k with
    | zero => exact ⟨0,Walk.here⟩
    | succ k ih =>
      obtain ⟨s,t⟩ := ih (by omega) (by omega)
      obtain ⟨c,e⟩ := g.next (a+k) (by omega)
      exact ⟨_, Walk.step t e⟩
  · have order' : b ≤ a := by omega
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order'
    clear order
    induction k with
    | zero => exact ⟨0,Walk.here⟩
    | succ k ih =>
      obtain ⟨s,t⟩ := ih (by omega) (by omega)
      obtain ⟨c,e⟩ := g.prev (b+k) (by omega)
      exact ⟨_,walk_append (Walk.step Walk.here e) t⟩

theorem least_nat (P : Nat → Prop) (k : Nat) (hk : P k) :
    ∃ v, P v ∧ ∀ j, P j → v ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j < k ∧ P j
    · obtain ⟨j,jk,hj⟩ := h
      exact ih j jk hj
    · refine ⟨k,hk,?_⟩
      intro j hj
      have : ¬ j < k := fun lt => h ⟨j,lt,hj⟩
      omega

def Shortest (H : Graph) (a b : Nat) (s : Int) : Prop :=
  Walk H a b s ∧ ∀ t, Walk H a b t → s ≤ t

theorem shortest_exists (g : Grid n H) (nn : Nonnegative H) (ha : a ≤ n) (hb : b ≤ n) :
    ∃ s, Shortest H a b s := by
  obtain ⟨s,r⟩ := walk_exists g ha hb
  have hs : Walk H a b (s.toNat : Int) := by
    rw [Int.toNat_of_nonneg (walk_pos nn r)]
    exact r
  obtain ⟨v,hv,z⟩ := least_nat (fun k => Walk H a b (k : Int)) s.toNat hs
  refine ⟨_,hv,?_⟩
  intro t ht
  have e := Int.toNat_of_nonneg (walk_pos nn ht)
  have := z t.toNat (by rw [e]; exact ht)
  omega

theorem distances (g : Grid n H) (nn : Nonnegative H) (ha : a ≤ n) :
    ∃ D : Vec, D a = 0 ∧ Feasible H D ∧ ∀ b, b ≤ n → Shortest H a b (D b) := by
  have h : ∀ i, ∃ k, i ≤ n → Shortest H a i k := by
    intro i
    by_cases hi : i ≤ n
    · obtain ⟨k,t⟩ := shortest_exists g nn ha hi
      exact ⟨k,fun _ => t⟩
    · exact ⟨0,fun c => (hi c).elim⟩
  obtain ⟨D,hD⟩ := Classical.axiomOfChoice h
  refine ⟨D,?_,?_,hD⟩
  · have t := hD a ha
    have z := t.2 0 Walk.here
    have := walk_pos nn t.1
    omega
  · intro u v c e
    have uv := g.valid _ _ _ e
    have t := Walk.step (hD u uv.1).1 e
    have := (hD v uv.2).2 _ t
    omega

def reverse (H : Graph) : Graph := fun i j c => H j i c
def negate (p : Vec) : Vec := fun i => -p i

theorem rev_grid (g : Grid n H) : Grid n (reverse H) :=
  ⟨fun _ _ _ e => (g.valid _ _ _ e).symm, g.prev, g.next⟩

theorem rev_ok (ok : Feasible H z) : Feasible (reverse H) (negate z) := by
  intro i j c e
  have := ok j i c e
  unfold negate
  omega

theorem clipped (h₁ : Feasible H p) (h₂ : Feasible H z) (t : Int) :
    Feasible H (fun i => min (p i + t) (z i)) := by
  intro i j c e
  have := h₁ i j c e
  have := h₂ i j c e
  dsimp only
  omega

theorem all_ranges (h : Certificate n E w p f) (g : Grid n E) (ha : a ≤ n) :
    ∃ D R : Vec, (∀ b, b ≤ n →
        Shortest (slack E p f) a b (D b) ∧ Shortest (reverse (slack E p f)) a b (R b)) ∧
      Optimal n E w (plus p D) ∧ Optimal n E w (plus p (negate R)) ∧
      D a = 0 ∧ R a = 0 ∧
      ∀ b, b ≤ n → ∀ t : Int,
        ((∃ u, Optimal n E w u ∧ u b - u a = t) ↔
        (p b - p a - R b ≤ t ∧ t ≤ p b - p a + D b)) := by
  have grid := slack_grid h g
  have nn := slack_nonneg (f:=f) h.feasible
  obtain ⟨D,d₀,dok,ds⟩ := distances grid nn ha
  obtain ⟨R,r₀,rok,rs⟩ := distances (rev_grid grid) (fun _ _ _ e => nn _ _ _ e) ha
  have low : Feasible (slack E p f) (negate R) := rev_ok rok
  refine ⟨D,R,fun b hb => ⟨ds b hb,rs b hb⟩,optimal_shift h dok,
          optimal_shift h low,d₀,r₀,?_⟩
  intro b hb t
  constructor
  · rintro ⟨u,hu,rfl⟩
    have ok := (face_slack h).mp hu
    have up := walk_limit ok (ds b hb).1
    have down := walk_limit (rev_ok ok) (rs b hb).1
    unfold negate at down
    unfold diff at down up
    omega
  · rintro ⟨l,r⟩
    let k := t - (p b - p a - R b)
    refine ⟨_,optimal_shift h (clipped low dok k),?_⟩
    unfold plus negate k
    dsimp only
    omega

/-- Undoing the root perturbation on a tree cut of size at most n. -/
theorem cut_sign {flow balance error n : Int}
    (hn : 0 ≤ n) (he : error ≤ n) (hf : 0 ≤ flow)
    (equation : flow = (n+1)*balance + error) : 0 ≤ balance := by
  by_cases h : 0 ≤ balance
  · exact h
  · have k : balance ≤ -1 := by omega
    have t := Int.mul_le_mul_of_nonneg_left k (by omega : 0 ≤ n+1)
    rw [Int.mul_neg, Int.mul_one] at t
    omega

#print axioms score_flow
#print axioms weak_bound
#print axioms certificate_optimal
#print axioms face_slack
#print axioms flip_witness
#print axioms fixed_iff
#print axioms distances
#print axioms all_ranges
#print axioms cut_sign

end OptimalSelections
