import Std

/-! Ordered integer jobs on identical machines. Cuts start at zero. A vector
    s gives the number of selected jobs in each suffix, with s n = 0. -/

namespace AgreeableMachines
set_option autoImplicit false

abbrev Vec := Nat → Nat

def total (f : Vec) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem total_shift (f : Vec) (n : Nat) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    have p := congrArg (fun x => x + f (k+1)) ih
    simpa only [total, Nat.add_assoc] using p

theorem total_mono {f g : Vec} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    exact Nat.add_le_add (ih fun i l => h i (by omega)) (h k (by omega))

theorem total_gap {f g : Vec} {n c : Nat} (h : ∀ i, i < n → f i ≤ g i + c) :
    total f n ≤ total g n + c*n := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    have p := ih fun i l => h i (by omega)
    have a := h k (by omega)
    rw [total,total,Nat.mul_succ]
    omega

theorem total_ordered {f : Vec} {s h n : Nat}
    (head : ∀ i, i < n → i ≤ h → f i ≤ s) (tail : ∀ i, i < n → f i ≤ s+1) :
    total f n ≤ s*n + (n-(h+1)) := by
  induction n with
  | zero => simp [total]
  | succ k ih =>
    have p := ih (fun i l => head i (by omega)) (fun i l => tail i (by omega))
    rw [total,Nat.mul_succ]
    by_cases a : k ≤ h
    · have := head k (by omega) a
      omega
    · have := tail k (by omega)
      omega

def share (m s h : Nat) := (s+h)/m

theorem share_sum {m : Nat} (hm : 0 < m) (s : Nat) : total (share m s) m = s := by
  induction s with
  | zero =>
    have h := total_gap (f := share m 0) (g := fun _ => 0) (n := m) (c := 0) (by
      intro i hi
      simp [share, Nat.div_eq_of_lt hi])
    have z : ∀ k, total (fun _ => 0) k = 0 := by
      intro k
      induction k <;> simp_all [total]
    rw [z] at h
    omega
  | succ s ih =>
    have shift : share m (s+1) = fun i => share m s (i+1) := by
      funext i
      unfold share
      rw [show s+1+i=s+(i+1) by omega]
    have h := total_shift (share m s) m
    rw [total, ih, ← shift] at h
    have h₁ : share m s m = share m s 0 + 1 := by
      simp only [share,Nat.add_zero,Nat.add_div_right _ hm]
    omega

theorem share_gap {m s t c h : Nat} (hm : 0 < m) (hgap : s ≤ t + c*m) :
    share m s h ≤ share m t h + c := by
  unfold share
  rw [← Nat.add_mul_div_right (t+h) c hm]
  exact Nat.div_le_div_right (by omega)

theorem share_fits {m s h : Nat} {f : Vec} (hm : 0 < m) (hh : h < m)
    (head : ∀ i, i < m → i ≤ h → f i ≤ f h)
    (tail : ∀ i, i < m → f i ≤ f h + 1) (hs : s ≤ total f m) :
    share m s h ≤ f h := by
  have h₀ := total_ordered head tail
  unfold share
  rw [Nat.div_le_iff_le_mul hm]
  omega

def Bits (n : Nat) (s : Vec) : Prop :=
  s n = 0 ∧ ∀ i, i < n → s (i+1) ≤ s i ∧ s i ≤ s (i+1) + 1

theorem bits_descend {n : Nat} {s : Vec} (hs : Bits n s) {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ n) : s j ≤ s i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ k ih =>
    by_cases h : k+1 = i
    · rw [h]
      exact Nat.le_refl _
    · exact Nat.le_trans (hs.2 k (by omega)).1 (ih (by omega) (by omega))

/-- A realized machine admits idle time and is represented by its clocks.
    Each selected job in its ordered subsequence runs from T(i+1)-q to T(i+1). -/
def Runs (n q : Nat) (r d s : Vec) (finish : Nat) : Prop :=
  Bits n s ∧ ∃ T : Vec, T 0 = 0 ∧ T n ≤ finish ∧
    ∀ i, i < n →
      max (T i) (r i) + q*(s i-s (i+1)) ≤ T (i+1) ∧ T (i+1) ≤ d i

def load (q : Nat) (r s : Vec) (a b : Nat) := r a + q*(s a-s b)

def clock (q : Nat) (r s : Vec) : Vec
  | 0 => 0
  | i+1 => max (clock q r s i) (r i) + q*(s i-s (i+1))

theorem load_succ {q n a b : Nat} {r s : Vec} (hs : Bits n s)
    (hab : a ≤ b) (hb : b < n) :
    load q r s a (b+1) = load q r s a b + q*(s b-s (b+1)) := by
  have h := bits_descend hs hab (Nat.le_of_lt hb)
  have k := (hs.2 b hb).1
  have e : s a - s (b+1) = s a - s b + (s b - s (b+1)) := by omega
  simp only [load,e,Nat.mul_add,Nat.add_assoc]

theorem load_bound {q n a b : Nat} {r s T : Vec} (hs : Bits n s)
    (h : ∀ i, i < n → max (T i) (r i) + q*(s i-s (i+1)) ≤ T (i+1))
    (hab : a < b) (hb : b ≤ n) : load q r s a b ≤ T b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h' := h b (by omega)
    by_cases ha : a = b
    · subst a
      unfold load
      omega
    · rw [load_succ hs (by omega) (by omega)]
      have := ih (by omega) (by omega)
      omega

theorem clock_attains {q n b : Nat} {r s : Vec} (hs : Bits n s)
    (hp : 0 < b) (hb : b ≤ n) :
    ∃ a, a < b ∧ clock q r s b = load q r s a b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases h : clock q r s k ≤ r k
    · exact ⟨k, Nat.lt_succ_self _, by rw [clock, Nat.max_eq_right h, load]⟩
    · have hk : 0 < k := by
        cases k with
        | zero => simp [clock] at h
        | succ _ => omega
      obtain ⟨a, ha, eq⟩ := ih hk (by omega)
      refine ⟨a, by omega, ?_⟩
      rw [clock,Nat.max_eq_left (Nat.le_of_not_ge h),eq,load_succ hs (by omega) (by omega)]

theorem runs_iff {q n finish : Nat} {r d s : Vec} :
    Runs n q r d s finish ↔ Bits n s ∧
      (∀ a b, a < b → b ≤ n → load q r s a b ≤ d (b-1)) ∧
      (∀ a, a < n → load q r s a n ≤ finish) := by
  constructor
  · rintro ⟨hs,T,_,ht,steps⟩
    have h := fun i hi => (steps i hi).1
    refine ⟨hs, ?_, ?_⟩
    · intro a b hab hb
      have bound := load_bound hs h hab hb
      have z := (steps (b-1) (by omega)).2
      rw [show b-1+1=b by omega] at z
      exact Nat.le_trans bound z
    · exact fun a ha => Nat.le_trans (load_bound hs h ha (Nat.le_refl n)) ht
  · rintro ⟨hs,hd,hf⟩
    refine ⟨hs, clock q r s, rfl, ?_, ?_⟩
    · by_cases h : 0 < n
      · obtain ⟨a, ha, eq⟩ := clock_attains (q:=q) (r:=r) hs h (Nat.le_refl n)
        rw [eq]
        exact hf a ha
      · have e : n=0 := by omega
        rw [e,clock]
        omega
    · intro i hi
      refine ⟨Nat.le_refl _, ?_⟩
      obtain ⟨a, ha, eq⟩ := clock_attains (q:=q) (r:=r) (b:=i+1) hs (by omega) (by omega)
      rw [eq]
      exact hd a (i+1) ha (by omega)

/-- The needed endpoint relation follows from ordered releases and r i ≤ d i. -/
def Proper (n : Nat) (r d : Vec) : Prop :=
  ∀ a b, a < b → b ≤ n → r a ≤ d (b-1)

structure Band (n m q : Nat) (r y : Vec) : Prop where
  sorted : ∀ h k, h ≤ k → k < m → y h ≤ y k
  spread : ∀ h k, h < m → k < m → y k ≤ y h + q
  ready : ∀ a h, a < n → h < m → r a ≤ y h

def caps (m q : Nat) (r y : Vec) (a : Nat) : Nat :=
  total (fun h => (y h-r a)/q) m

def Windows (n m q : Nat) (r d s : Vec) : Prop :=
  ∀ a b, a < b → b ≤ n → s a ≤ s b + ((d (b-1)-r a)/q)*m

def Constraints (n m q : Nat) (r d y s : Vec) : Prop :=
  Bits n s ∧ Windows n m q r d s ∧ ∀ a, a < n → s a ≤ caps m q r y a

/-- Per-machine suffix counts. At most one machine's count can drop per
    step because their sum is the input selection's suffix count. -/
def Assignment (n m q : Nat) (r d y s : Vec) : Prop :=
  Bits n s ∧ ∃ machines : Nat → Vec,
    (∀ h, h < m → Runs n q r d (machines h) (y h)) ∧
    ∀ i, i ≤ n → total (fun h => machines h i) m = s i

theorem load_iff {q a b t : Nat} {r s : Vec} (hq : 0 < q) (ht : r a ≤ t) :
    load q r s a b ≤ t ↔ s a ≤ s b + (t-r a)/q := by
  unfold load
  rw [Nat.mul_comm, Nat.add_comm (r a), ← Nat.le_sub_iff_add_le ht,
      ← Nat.le_div_iff_mul_le hq, Nat.sub_le_iff_le_add, Nat.add_comm _ (s b)]

theorem lane_bits {m n h : Nat} {s : Vec} (hm : 0 < m) (hh : h < m) (hs : Bits n s) :
    Bits n (fun i => share m (s i) h) := by
  constructor
  · simp [share,hs.1,Nat.div_eq_of_lt hh]
  · intro i hi
    have a := hs.2 i hi
    exact ⟨Nat.div_le_div_right (by omega),
       share_gap (c:=1) hm (by rw [Nat.one_mul]; omega)⟩

theorem assignment_iff {m n q : Nat} {r d y s : Vec}
    (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d) (hy : Band n m q r y) :
    Assignment n m q r d y s ↔ Constraints n m q r d y s := by
  constructor
  · rintro ⟨hs,t,runs,eq⟩
    refine ⟨hs, ?_, ?_⟩
    · intro a b hab hb
      rw [← eq a (by omega), ← eq b hb]
      apply total_gap
      intro h hh
      exact (load_iff hq (hd a b hab hb)).mp ((runs_iff.mp (runs h hh)).2.1 a b hab hb)
    · intro a ha
      rw [← eq a (by omega)]
      apply total_mono
      intro h hh
      obtain ⟨ht,_,he⟩ := runs_iff.mp (runs h hh)
      have z := (load_iff hq (hy.ready a h ha hh)).mp (he a ha)
      simpa only [ht.1,Nat.zero_add] using z
  · rintro ⟨hs,hw,hc⟩
    refine ⟨hs, fun h i => share m (s i) h, ?_, ?_⟩
    · intro h hh
      have bits := lane_bits hm hh hs
      apply runs_iff.mpr
      refine ⟨bits, ?_, ?_⟩
      · intro a b hab hb
        exact (load_iff hq (hd a b hab hb)).mpr (share_gap hm (hw a b hab hb))
      · intro a ha
        apply (load_iff hq (hy.ready a h ha hh)).mpr
        change share m (s a) h ≤ share m (s n) h + _
        have hb : share m (s n) h = 0 := bits.1
        rw [hb,Nat.zero_add]
        refine share_fits (f := fun i => (y i - r a)/q) hm hh ?_ ?_ (hc a ha)
        · intro i _ hi
          have := hy.sorted i h hi hh
          exact Nat.div_le_div_right (by omega)
        · intro i hi
          have := hy.spread h i hh hi
          rw [← Nat.add_div_right _ hq]
          exact Nat.div_le_div_right (by omega)
    · intro i _
      exact share_sum hm (s i)

theorem total_const (c m : Nat) : total (fun _ => c) m = c*m := by
  induction m with
  | zero => simp [total]
  | succ k ih => rw [total, ih, Nat.mul_succ]

theorem ordinary_iff {m n q : Nat} {r d s : Vec} (hm : 0 < m) (hq : 0 < q)
    (hd : Proper n r d) :
    Assignment n m q r d (fun _ => d (n-1)) s ↔ Bits n s ∧ Windows n m q r d s := by
  have hy : Band n m q r (fun _ => d (n-1)) := by
    constructor
    · intro h k _ _
      exact Nat.le_refl _
    · intro h k _ _
      omega
    · intro a h ha _
      exact hd a n ha (Nat.le_refl n)
  rw [assignment_iff hm hq hd hy]
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨hs,hw⟩
    refine ⟨hs,hw,?_⟩
    intro a ha
    unfold caps
    rw [total_const]
    have t := hw a n ha (Nat.le_refl n)
    simpa only [hs.1, Nat.zero_add] using t

def rotate (m q : Nat) (y : Vec) : Vec
  | 0 => y (m-1)-q
  | h+1 => y h

def Ready (n m q : Nat) (r y : Vec) : Prop :=
  ∀ a, a < n → r a + q ≤ y (m-1)

theorem rotate_band {m n q : Nat} {r y : Vec}
    (hm : 0 < m) (hy : Band n m q r y) (openLast : Ready n m q r y) :
    Band n m q r (rotate m q y) := by
  constructor
  · intro h k hk km
    cases h with
    | zero =>
      cases k with
      | zero => exact Nat.le_refl _
      | succ i =>
        simp only [rotate]
        have := hy.spread i (m-1) (by omega) (by omega)
        omega
    | succ i =>
      cases k with
      | zero => omega
      | succ j => exact hy.sorted i j (by omega) (by omega)
  · intro h k hm' km
    cases h with
    | zero =>
      cases k with
      | zero => omega
      | succ i =>
        simp only [rotate]
        have := hy.sorted i (m-1) (by omega) (by omega)
        omega
    | succ i =>
      cases k with
      | zero =>
        simp only [rotate]
        have := hy.spread i (m-1) (by omega) (by omega)
        omega
      | succ j => exact hy.spread i j (by omega) (by omega)
  · intro a h ha hh
    cases h with
    | zero =>
      have := openLast a ha
      simp only [rotate]
      omega
    | succ i => exact hy.ready a i ha (by omega)

theorem caps_rotate {m q a : Nat} {r y : Vec} (hm : 0 < m) (hq : 0 < q)
    (fit : r a + q ≤ y (m-1)) :
    caps m q r (rotate m q y) a + 1 = caps m q r y a := by
  cases m with
  | zero => omega
  | succ k =>
    have h : r a + q ≤ y k := fit
    have p : (y k - q - r a)/q + 1 = (y k - r a)/q := by
      rw [← Nat.add_div_right _ hq, show y k-q-r a+q=y k-r a by omega]
    unfold caps
    rw [total_shift, total]
    simp only [rotate, Nat.add_sub_cancel]
    omega

theorem caps_mono {m q : Nat} {r y z : Vec} (h : ∀ i, i < m → y i ≤ z i) (a : Nat) :
    caps m q r y a ≤ caps m q r z a := by
  apply total_mono
  intro i hi
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (h i hi) (r a))


def sm (s t : Vec) : Vec := fun i => min (s i + 1) (t i)
def sj (s t : Vec) : Vec := fun i => max (s i) (t i - 1)

theorem move_bits {n : Nat} {s t : Vec} (hs : Bits n s) (ht : Bits n t) :
    Bits n (sm s t) ∧ Bits n (sj s t) := by
  constructor
  · constructor
    · simp [sm, hs.1, ht.1]
    · intro i hi
      have := hs.2 i hi
      have := ht.2 i hi
      simp only [sm]
      omega
  · constructor
    · simp [sj, hs.1, ht.1]
    · intro i hi
      have := hs.2 i hi
      have := ht.2 i hi
      simp only [sj]
      omega

theorem move_windows {n m q : Nat} {r d s t : Vec}
    (hs : Windows n m q r d s) (ht : Windows n m q r d t) :
    Windows n m q r d (sm s t) ∧ Windows n m q r d (sj s t) := by
  constructor <;> intro a b hab hb
  all_goals
    have := hs a b hab hb
    have := ht a b hab hb
    simp only [sm, sj]
    omega

def reward (w s : Vec) (n : Nat) := total (fun i => w i * (s i - s (i+1))) n

theorem reward_add {n : Nat} {s t : Vec} (hs : Bits n s) (ht : Bits n t) (w : Vec) :
    reward w (sm s t) n + reward w (sj s t) n = reward w s n + reward w t n := by
  have step : ∀ i, i < n →
      (sm s t i - sm s t (i+1)) + (sj s t i - sj s t (i+1))
        = (s i - s (i+1)) + (t i - t (i+1)) := by
    intro i hi
    have := hs.2 i hi
    have := ht.2 i hi
    have := (move_bits hs ht).1.2 i hi
    have := (move_bits hs ht).2.2 i hi
    have a : ∀ k, sm s t k + sj s t k = s k + t k := by
      intro k
      simp only [sm,sj]
      omega
    have := a i
    have := a (i+1)
    omega
  suffices h : ∀ k, k ≤ n →
      reward w (sm s t) k + reward w (sj s t) k = reward w s k + reward w t k from
    h n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := ih (by omega)
    have b := congrArg (fun x => w k*x) (step k (by omega))
    simp only [Nat.mul_add] at b
    unfold reward at a ⊢
    simp only [total]
    omega

def Best (n m q : Nat) (r d y w : Vec) (v : Nat) : Prop :=
  ∃ s, Assignment n m q r d y s ∧ reward w s n = v ∧
    ∀ t, Assignment n m q r d y t → reward w t n ≤ v

theorem bounded_best (P : Nat → Prop) (h : P 0) (n : Nat) :
    ∃ k, P k ∧ k ≤ n ∧ ∀ j, j ≤ n → P j → j ≤ k := by
  induction n with
  | zero => exact ⟨0,h,Nat.le_refl _,fun j hj _ => hj⟩
  | succ n ih =>
    by_cases yes : P (n+1)
    · exact ⟨n+1,yes,Nat.le_refl _,fun j hj _ => hj⟩
    · obtain ⟨k,hk,kn,b⟩ := ih
      refine ⟨k,hk,by omega,?_⟩
      intro j hj hp
      have : j ≠ n+1 := fun e => yes (e ▸ hp)
      exact b j (by omega) hp

theorem best_exists {n m q : Nat} {r d y : Vec} (hm : 0 < m)
    (hq : 0 < q) (hd : Proper n r d) (hy : Band n m q r y) (w : Vec) :
    ∃ v, Best n m q r d y w v := by
  let P := fun v => ∃ s, Assignment n m q r d y s ∧ reward w s n = v
  have zero : P 0 := by
    refine ⟨fun _ => 0, (assignment_iff hm hq hd hy).mpr ?_, ?_⟩
    · simp [Constraints, Bits, Windows]
    · simp [reward, total_const]
  obtain ⟨k,⟨s,h,e⟩,_,b⟩ := bounded_best P zero (total w n)
  refine ⟨k,s,h,e,?_⟩
  intro t ht
  apply b _ _ ⟨t,ht,rfl⟩
  apply total_mono
  intro i hi
  have z := ht.1.2 i hi
  have : t i - t (i+1) ≤ 1 := by omega
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (w i) this

theorem exchange {n m q : Nat} {r d y z s t : Vec} (hm : 0 < m) (hq : 0 < q)
    (hd : Proper n r d) (hy : Band n m q r y) (hz : Band n m q r z)
    (oy : Ready n m q r y) (oz : Ready n m q r z) (le : ∀ i, i < m → y i ≤ z i)
    (hs : Assignment n m q r d (rotate m q y) s) (ht : Assignment n m q r d z t) :
    Assignment n m q r d y (sm s t) ∧
      Assignment n m q r d (rotate m q z) (sj s t) := by
  obtain ⟨bs,ws,cs⟩ := (assignment_iff hm hq hd (rotate_band hm hy oy)).mp hs
  obtain ⟨bt,wt,ct⟩ := (assignment_iff hm hq hd hz).mp ht
  obtain ⟨bm,bj⟩ := move_bits bs bt
  obtain ⟨wm,wj⟩ := move_windows ws wt
  constructor
  · refine (assignment_iff hm hq hd hy).mpr ⟨bm,wm,?_⟩
    intro a ha
    have := cs a ha
    have := caps_rotate hm hq (oy a ha)
    unfold sm
    omega
  · refine (assignment_iff hm hq hd (rotate_band hm hz oz)).mpr ⟨bj,wj,?_⟩
    intro a ha
    have := cs a ha
    have := ct a ha
    have := caps_rotate hm hq (oy a ha)
    have := caps_rotate hm hq (oz a ha)
    have := caps_mono (r:=r) (q:=q) le a
    unfold sj
    omega

theorem diminishing {n m q a b c e : Nat} {r d y z w : Vec}
    (hm : 0 < m) (hq : 0 < q) (hd : Proper n r d)
    (hy : Band n m q r y) (hz : Band n m q r z)
    (oy : Ready n m q r y) (oz : Ready n m q r z) (le : ∀ i, i < m → y i ≤ z i)
    (bestY : Best n m q r d y w a) (bestRY : Best n m q r d (rotate m q y) w b)
    (bestZ : Best n m q r d z w c) (bestRZ : Best n m q r d (rotate m q z) w e) :
    c + b ≤ a + e := by
  obtain ⟨s,hs,es,_⟩ := bestRY
  obtain ⟨t,ht,et,_⟩ := bestZ
  obtain ⟨_,_,_,ya⟩ := bestY
  obtain ⟨_,_,_,ze⟩ := bestRZ
  have ⟨h₁,h₂⟩ := exchange hm hq hd hy hz oy oz le hs ht
  have := ya _ h₁
  have := ze _ h₂
  have := reward_add hs.1 ht.1 w
  omega

#print axioms share_sum
#print axioms runs_iff
#print axioms assignment_iff
#print axioms ordinary_iff
#print axioms rotate_band
#print axioms caps_rotate
#print axioms best_exists
#print axioms exchange
#print axioms diminishing

end AgreeableMachines
