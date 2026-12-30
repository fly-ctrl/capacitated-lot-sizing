import Bridge

/-! Unrestricted execution orders on each machine.

    A selected job i on machine h occupies [endTime h i - q, endTime h i).
    Disjointness is required for every pair in either order. Suffix counts
    encode the selection decisions only, not an assumed execution order. -/

namespace AnyOrder
set_option autoImplicit false

open AgreeableMachines
open MachineBridge
open OptimalSelections

def selected (s : NVec) (i : Nat) : Prop := s (i+1) < s i

def jobs (s : NVec) (a b : Nat) : List Nat :=
  (List.range' a (b-a)).filter fun i => decide (s (i+1) < s i)

def Disjoint (n q : Nat) (s t : NVec) : Prop :=
  ∀ i j, i < n → j < n → selected s i → selected s j → i ≠ j →
    t i + q ≤ t j ∨ t j + q ≤ t i

def Lane (n q : Nat) (r d s : NVec) (finish : Nat) : Prop :=
  Bits n s ∧ ∃ t : NVec, Disjoint n q s t ∧
    ∀ i, i < n → selected s i → r i + q ≤ t i ∧ t i ≤ d i ∧ t i ≤ finish

def Execution (n m q : Nat) (r d y s : NVec) : Prop :=
  Bits n s ∧ ∃ lines : Nat → NVec,
    (∀ h, h < m → Lane n q r d (lines h) (y h)) ∧
    ∀ i, i ≤ n → total (fun h => lines h i) m = s i

structure Agree (n : Nat) (r d : NVec) : Prop where
  fit : ∀ i, i < n → r i ≤ d i
  order : ∀ i j, i ≤ j → j < n → r i ≤ r j ∧ d i ≤ d j

variable {n m q a b finish : Nat} {r d y s t w : NVec}

theorem proper (h : Agree n r d) : Proper n r d := by
  intro i j ij jn
  exact Nat.le_trans (h.fit i (by omega)) (h.order i (j-1) (by omega) (by omega)).2

theorem mem_jobs {i : Nat} (ab : a ≤ b) : i ∈ jobs s a b ↔ a ≤ i ∧ i < b ∧ selected s i := by
  simp only [jobs,List.mem_filter,List.mem_range'_1,decide_eq_true_eq,selected]
  omega

theorem jobs_length (h : Bits n s) (ab : a ≤ b) (bn : b ≤ n) :
    (jobs s a b).length = s a - s b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [jobs]
  | succ k ih =>
    by_cases atEnd : a = k+1
    · subst a
      simp [jobs]
    · have ak : a ≤ k := by omega
      have z := ih ak (by omega)
      have small := h.2 k (by omega)
      have large := bits_descend h ak (by omega)
      unfold jobs at z ⊢
      rw [show k+1-a = (k-a)+1 by omega,List.range'_concat,List.filter_append,
          List.length_append,z,Nat.one_mul,show a+(k-a)=k by omega]
      by_cases used : s (k+1) < s k
      · simp [used]
        omega
      · simp [used]
        omega

theorem bucket_strict {u v R : Nat} (hq : 0 < q) (h : R ≤ u) (step : u+q ≤ v) :
    (u-R)/q < (v-R)/q := by
  have p := Nat.div_le_div_right (c:=q) (by omega : u-R+q ≤ v-R)
  rw [Nat.add_div_right _ hq] at p
  omega

theorem separated_count {R D : Nat} (hq : 0 < q) (h : Bits n s)
    (dis : Disjoint n q s t) (ab : a ≤ b) (bn : b ≤ n)
    (inside : ∀ i, a ≤ i → i < b → selected s i → R+q ≤ t i ∧ t i ≤ D) :
    s a - s b ≤ (D-R)/q := by
  let bucket := fun i => (t i - R)/q
  have inj : ((jobs s a b).map bucket).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    have nodup : (jobs s a b).Nodup :=
      List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp nodup)
    intro i j mi mj ne
    obtain ⟨ai,ib,xi⟩ := (mem_jobs ab).mp mi
    obtain ⟨aj,jb,xj⟩ := (mem_jobs ab).mp mj
    have := inside i ai ib xi
    have := inside j aj jb xj
    unfold bucket
    rcases dis i j (by omega) (by omega) xi xj ne with l|l
    · exact Nat.ne_of_lt (bucket_strict hq (by omega) l)
    · exact Ne.symm (Nat.ne_of_lt (bucket_strict hq (by omega) l))
  have sub : (jobs s a b).map bucket ⊆ List.range' 1 ((D-R)/q) := by
    intro j hj
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hj
    obtain ⟨ai,ib,xi⟩ := (mem_jobs ab).mp mi
    have p := inside i ai ib xi
    have lo : 1 ≤ bucket i := by
      unfold bucket
      rw [Nat.le_div_iff_mul_le hq,Nat.one_mul]
      omega
    have hi : bucket i ≤ (D-R)/q := Nat.div_le_div_right (by omega)
    rw [List.mem_range'_1]
    omega
  have c := inj.length_le_of_subset sub
  rwa [List.length_range', List.length_map, jobs_length h ab bn] at c

theorem lane_iff (hq : 0 < q) (agree : Agree n r d)
    (ready : ∀ i, i < n → r i ≤ finish) :
    Lane n q r d s finish ↔ Runs n q r d s finish := by
  constructor
  · rintro ⟨bits,t,dis,ht⟩
    refine runs_iff.mpr ⟨bits,?_,?_⟩
    · intro a b ab bn
      apply (load_iff hq (proper agree a b ab bn)).mpr
      have h : s a - s b ≤ (d (b-1)-r a)/q := by
        apply separated_count (R:=r a) (D:=d (b-1)) hq bits dis (Nat.le_of_lt ab) bn
        intro i ai ib xi
        have := (agree.order a i ai (by omega)).1
        have := (agree.order i (b-1) (by omega) (by omega)).2
        have := ht i (by omega) xi
        omega
      omega
    · intro a ha
      apply (load_iff hq (ready _ ha)).mpr
      have h : s a - s n ≤ (finish-r a)/q := by
        apply separated_count (R:=r a) (D:=finish) hq bits dis
            (Nat.le_of_lt ha) (Nat.le_refl n)
        intro i ai hin xi
        have := (agree.order a i ai hin).1
        have := ht i hin xi
        omega
      omega
  · rintro ⟨bits,T,_,last,step⟩
    have mono : ∀ i j, i ≤ j → j ≤ n → T i ≤ T j := by
      intro i j ij jn
      induction j with
      | zero =>
        have : i = 0 := by omega
        subst i
        exact Nat.le_refl _
      | succ k ih =>
        by_cases eq : i = k+1
        · subst i
          exact Nat.le_refl _
        · have := ih (by omega) (by omega)
          have := step k (by omega)
          omega
    have fits : ∀ i, i < n → selected s i →
        max (T i) (r i) + q ≤ T (i+1) := by
      intro i hi xi
      have a := bits.2 i hi
      unfold selected at xi
      have b := (step i hi).1
      rwa [show s i - s (i+1) = 1 by omega,Nat.mul_one] at b
    refine ⟨bits,fun i => T (i+1),?_,?_⟩
    · intro i j hin hjn xi xj ne
      dsimp only
      by_cases h : i < j
      · have := mono (i+1) j h (by omega)
        have := fits j hjn xj
        omega
      · have := mono (j+1) i (by omega) (by omega)
        have := fits i hin xi
        omega
    · intro i hi xi
      have := mono (i+1) n hi (Nat.le_refl _)
      have := step i hi
      have := fits i hi xi
      dsimp only
      omega

theorem execution_iff (hq : 0 < q) (agree : Agree n r d)
    (ready : ∀ i h, i < n → h < m → r i ≤ y h) :
    Execution n m q r d y s ↔ Assignment n m q r d y s := by
  constructor
  · rintro ⟨bits,lines,lanes,eq⟩
    exact ⟨bits,lines,fun h hh =>
      (lane_iff hq agree (fun i hi => ready i h hi hh)).mp (lanes h hh),eq⟩
  · rintro ⟨bits,lines,lanes,eq⟩
    exact ⟨bits,lines,fun h hh =>
      (lane_iff hq agree (fun i hi => ready i h hi hh)).mpr (lanes h hh),eq⟩

theorem terminal_execution (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d)
    (hy : Band n m q r y) :
    Execution n m q r d y s ↔ Constraints n m q r d y s := by
  rw [execution_iff hq agree hy.ready, assignment_iff hm hq (proper agree) hy]

theorem ordinary_execution (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d) :
    Execution n m q r d (fun _ => d (n-1)) s ↔ Bits n s ∧ Windows n m q r d s := by
  have ready : ∀ i h, i < n → h < m → r i ≤ d (n-1) :=
    fun i _ hi _ => proper agree i n hi (Nat.le_refl n)
  rw [execution_iff hq agree ready, ordinary_iff hm hq (proper agree)]

def BestAny (n m q : Nat) (r d y w : NVec) (v : Nat) : Prop :=
  ∃ s, Execution n m q r d y s ∧ reward w s n = v ∧
    ∀ t, Execution n m q r d y t → reward w t n ≤ v

theorem best_iff {v : Nat} (hq : 0 < q) (agree : Agree n r d) (hy : Band n m q r y) :
    BestAny n m q r d y w v ↔ Best n m q r d y w v := by
  simp only [BestAny,Best,execution_iff hq agree hy.ready]

theorem gain_inequality {z : NVec} {u v c e : Nat} (hm : 0 < m) (hq : 0 < q)
    (agree : Agree n r d) (hy : Band n m q r y) (hz : Band n m q r z)
    (oy : Ready n m q r y) (oz : Ready n m q r z) (le : ∀ i, i < m → y i ≤ z i)
    (bestY : BestAny n m q r d y w u) (bestRY : BestAny n m q r d (rotate m q y) w v)
    (bestZ : BestAny n m q r d z w c) (bestRZ : BestAny n m q r d (rotate m q z) w e) :
    c + v ≤ u + e :=
  diminishing hm hq (proper agree) hy hz oy oz le
    ((best_iff hq agree hy).mp bestY)
    ((best_iff hq agree (rotate_band hm hy oy)).mp bestRY)
    ((best_iff hq agree hz).mp bestZ)
    ((best_iff hq agree (rotate_band hm hz oz)).mp bestRZ)

def Global (n m q : Nat) (r d w s : NVec) : Prop :=
  Execution n m q r d (fun _ => d (n-1)) s ∧
    ∀ t, Execution n m q r d (fun _ => d (n-1)) t → reward w t n ≤ reward w s n

theorem global_iff (hq : 0 < q) (agree : Agree n r d) :
    Global n m q r d w s ↔ Wins n m q r d w s := by
  have ready : ∀ i h, i < n → h < m → r i ≤ d (n-1) :=
    fun i _ hi _ => proper agree i n hi (Nat.le_refl n)
  have e := @execution_iff n m q r d (fun _ => d (n-1))
  simp only [Global,Wins,Realized,e hq agree ready]

variable {p : ZVec} {f : List Arc}

theorem certified (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    Global n m q r d w (suffix n p) ∧
    (reward w (suffix n p) n : Int) = expense f := by
  rw [global_iff hq agree]
  exact certified_schedule hm hq (proper agree) h

theorem fixed_job {i : Nat} (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d) (hi : i < n)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    (∀ t, Global n m q r d w t → (t i : Int) - t (i+1) = p (i+1) - p i) ↔
      (ZeroReach (slack (Bounds n m q r d) p f) i (i+1) ∧
       ZeroReach (slack (Bounds n m q r d) p f) (i+1) i) := by
  simp only [global_iff hq agree]
  exact status hm hq (proper agree) hi h

theorem ranges (hm : 0 < m) (hq : 0 < q) (agree : Agree n r d) (ha : a ≤ n)
    (h : Certificate n (Bounds n m q r d) (lift w) p f) :
    ∃ D R : ZVec,
      Global n m q r d w (suffix n (plus p D)) ∧
      Global n m q r d w (suffix n (plus p (negate R))) ∧ D a = 0 ∧ R a = 0 ∧
      ∀ b, b ≤ n →
        Shortest (slack (Bounds n m q r d) p f) a b (D b) ∧
        Shortest (reverse (slack (Bounds n m q r d) p f)) a b (R b) ∧
        ∀ t : Int, ((∃ s, Global n m q r d w s ∧ (s a : Int) - s b = t) ↔
            (p b - p a - R b ≤ t ∧ t ≤ p b - p a + D b)) := by
  simp only [global_iff hq agree]
  exact winning_ranges hm hq (proper agree) ha h

#print axioms jobs_length
#print axioms separated_count
#print axioms lane_iff
#print axioms terminal_execution
#print axioms ordinary_execution
#print axioms gain_inequality
#print axioms certified
#print axioms fixed_job
#print axioms ranges

end AnyOrder
