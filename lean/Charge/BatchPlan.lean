import Charge.Tilt

/-!
Real-valued demands, prices and inventory. Physical plans use the price of the
actual positive production, without paying for unused capacity. A plan list
is in reverse chronological order, so one constructor is one complete period.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

def rest (q t : ℝ) (m : ℕ) (x : ℝ) := max 0 (x-pick q t m x*q)

variable {q Z f t x y : ℝ} {g : ℝ → ℝ} {m : ℕ}

theorem rest_ok (hq : 0 < q) (ct : t ≤ Z) (hz : 0 ≤ Z) (hx : x ≤ Z+m*q) :
    0 ≤ rest q t m x ∧ rest q t m x ≤ Z :=
  ⟨le_max_left _ _,max_le hz (remainder_le hq ct hx)⟩

theorem made_ok (hq : 0 < q) (t : ℝ) (m : ℕ) (hx : 0 ≤ x) :
    0 ≤ x-rest q t m x ∧ x-rest q t m x ≤ m*q := by
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) (pick q t m x)) hq.le
  have hi := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (pick_le q t x m)) hq.le
  have h : rest q t m x ≤ x := max_le hx (by linarith)
  exact ⟨by linarith,by linarith [show x-pick q t m x*q ≤ rest q t m x from le_max_right _ _]⟩

theorem made_count (hq : 0 < q) (ht : 0 ≤ t) (m : ℕ) (x : ℝ) :
    loss q 0 (x-rest q t m x) = pick q t m x := by
  have hb : pick q t m x ≤ loss q 0 x :=
    (min_le_right _ _).trans (loss_mono hq ht x)
  unfold rest
  rcases le_total (x-pick q t m x*q) 0 with h|h
  · rw [max_eq_left h,sub_zero]
    exact Nat.le_antisymm ((loss_le hq _ _ _).mpr (by linarith)) hb
  rw [max_eq_right h,sub_sub_cancel]
  apply Nat.le_antisymm
  · rw [loss_le hq]
    linarith
  apply (Nat.cast_le (α := ℝ)).mp
  exact le_of_mul_le_mul_right (by simpa using reached hq 0 (pick q t m x*q)) hq

theorem Shape.realize (V : Shape q Z g) (hq : 0 < q) (C : Cut q Z f t g)
    (m : ℕ) (x : ℝ) :
    WW.batch q f t g m x =
      loss q 0 (x-rest q t m x)*f+g (rest q t m x) := by
  rw [made_count hq C.nn]
  unfold rest
  rcases le_total (x-pick q t m x*q) 0 with h|h
  · rw [max_eq_left h,← V.back h]
    rfl
  rw [max_eq_right h]
  rfl

theorem Shape.lower (V : Shape q Z g) (hq : 0 < q) (C : Cut q Z f t g)
    (hy : y ≤ Z) (hc : x-y ≤ m*q) :
    WW.batch q f t g m x ≤ loss q 0 (x-y)*f+g y := by
  have hc' := (loss_le hq 0 (x-y) m).mpr (by linarith)
  have hi : x-loss q 0 (x-y)*q ≤ y := by linarith [reached hq 0 (x-y)]
  exact (batch_lower hq C hc' (hi.trans hy)).trans (add_le_add le_rfl (V.mono hi hy))

structure Series where
  d : ℕ → ℝ
  H : ℕ → ℝ
  f : ℕ → ℝ
  p : ℕ → ℝ
  h : ℕ → ℝ
  m : ℕ → ℕ
  demand : ∀ i, 0 ≤ d i
  bound : ∀ i, 0 ≤ H i
  fee : ∀ i, 0 ≤ f i
  ww : ∀ i, p (i+1) ≤ p i + h i

namespace Series

def amountDue (A : Series) (q : ℝ) (i : ℕ) (v b : ℝ) :=
  loss q 0 v * A.f i + A.p i*v + A.h i*b

inductive Plan (A : Series) (q : ℝ) : ℕ → ℝ → List ℝ → ℝ → Prop
  | nil : Plan A q 0 0 [] 0
  | step {i b b' v c L} : Plan A q i b L c →
      b + v = A.d i + b' → 0 ≤ v → v ≤ A.m i*q → 0 ≤ b' → b' ≤ A.H i →
      Plan A q (i+1) b' (v::L) (c + A.amountDue q i v b')

def reach (A : Series) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => min (A.H i) (A.reach q i + A.m i*q - A.d i)

def live (A : Series) (q : ℝ) (n : ℕ) : Prop := ∀ i ≤ n, 0 ≤ A.reach q i

def profile (A : Series) (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | i+1 =>
    let g := A.profile q i
    let t := threshold q (A.reach q i) (A.f i) g
    tilt (batch q (A.f i) t g (A.m i)) (A.d i)
      (A.p i+A.h i-A.p (i+1)) (A.p i*A.d i)

def pivot (A : Series) (q : ℝ) (i : ℕ) :=
  threshold q (A.reach q i) (A.f i) (A.profile q i)

def value (A : Series) (q : ℝ) (n : ℕ) (b : ℝ) :=
  A.profile q n b + A.p n * b

def schedule (A : Series) (q : ℝ) : ℕ → ℝ → List ℝ
  | 0,_ => []
  | i+1,b =>
    let x := A.d i + b
    let y := rest q (A.pivot q i) (A.m i) x
    (x-y) :: A.schedule q i y

variable {A : Series} {n : ℕ} {b c : ℝ} {L : List ℝ}

theorem live.shorten (h : A.live q n) {i : ℕ} (hi : i ≤ n) : A.live q i :=
  fun j hj => h j (hj.trans hi)

theorem Plan.mem (h : A.Plan q n b L c) :
    A.live q n ∧ 0 ≤ b ∧ b ≤ A.reach q n ∧ L.length = n := by
  induction h with
  | nil => simp [live,reach]
  | @step i b b' v c L _ balance _ capacity lo hi ih =>
    obtain ⟨ok,_,bound,len⟩ := ih
    have hb : b' ≤ A.reach q (i+1) := by rw [reach]; exact le_min hi (by linarith)
    refine ⟨?_,lo,hb,by simp [len]⟩
    intro j hj
    by_cases he : j = i+1
    · rw [he]
      exact lo.trans hb
    exact ok j (by omega)

theorem live.shape (h : A.live q n) (hq : 0 < q) :
    Shape q (A.reach q n) (A.profile q n) := by
  induction n with
  | zero =>
    simp only [reach,profile]
    exact ⟨le_rfl,fun _ => rfl,fun _ _ => le_rfl,fun {x _} _ hu => ⟨x-1,by linarith,hu⟩,
      fun _ _ => le_rfl⟩
  | succ n ih =>
    have h0 := ih (h.shorten (Nat.le_succ n))
    have h1 := h0.batch hq (h0.cut hq (A.fee n)) (A.m n)
    rw [profile]
    apply h1.tilt hq (sub_nonneg.mpr (A.ww n)) _ (h _ le_rfl)
    rw [reach]
    linarith [min_le_right (A.H n) (A.reach q n + A.m n*q - A.d n)]

theorem live.cut (h : A.live q n) (hq : 0 < q) :
    Cut q (A.reach q n) (A.f n) (A.pivot q n) (A.profile q n) :=
  (h.shape hq).cut hq (A.fee n)

theorem next_value (A : Series) (q : ℝ) (n : ℕ) (hb : 0 ≤ b) :
    A.value q (n+1) b = A.p n*A.d n + (A.p n + A.h n)*b +
      batch q (A.f n) (A.pivot q n) (A.profile q n) (A.m n) (A.d n+b) := by
  rw [value,profile]
  rw [tilt_nonneg _ _ _ _ hb,pivot]
  ring

theorem recover (hq : 0 < q) (h : A.live q n) (hb : 0 ≤ b) (hz : b ≤ A.reach q n) :
    A.Plan q n b (A.schedule q n b) (A.value q n b) := by
  induction n generalizing b with
  | zero =>
    rw [reach] at hz
    rw [le_antisymm hz hb]
    simp only [schedule,value,profile,mul_zero,add_zero]
    exact Plan.nil
  | succ n ih =>
    have hl := h.shorten (Nat.le_succ n)
    have V := hl.shape hq
    have C := hl.cut hq
    have h1 : b ≤ A.H n := (le_min_iff.mp (by rwa [← reach] :
        b ≤ min (A.H n) (A.reach q n+A.m n*q-A.d n))).1
    have h2 : A.d n+b ≤ A.reach q n+A.m n*q := by
      rw [reach] at hz
      linarith [(le_min_iff.mp hz).2]
    let x := A.d n+b
    let y := rest q (A.pivot q n) (A.m n) x
    have hp := rest_ok hq C.le V.pos h2
    have hc := made_ok hq (A.pivot q n) (A.m n) (add_nonneg (A.demand n) hb)
    have pre := ih hl hp.1 hp.2
    have eq : A.value q (n+1) b = A.value q n y + A.amountDue q n (x-y) b := by
      rw [next_value _ _ _ hb, V.realize hq C,value,amountDue]
      dsimp [y,x]
      ring
    rw [eq,schedule]
    exact Plan.step pre (by ring) hc.1 hc.2 hb h1

theorem Plan.minimal (h : A.Plan q n b L c) (hq : 0 < q) : A.value q n b ≤ c := by
  induction h with
  | nil => simp [value,profile]
  | @step i b b' v c L h balance _ cap lo _ ih =>
    have hi := h.mem
    have hb : A.d i + b' - b = v := by linarith
    have hx := (hi.1.shape hq).lower hq (hi.1.cut hq) hi.2.2.1
      (m := A.m i) (x := A.d i+b') (by rwa [hb])
    rw [hb] at hx
    rw [next_value _ _ _ lo,amountDue]
    rw [value] at ih
    linarith [congrArg (A.p i * ·) balance]

theorem feasible (hq : 0 < q) :
    (∃ L c, A.Plan q n b L c) ↔ A.live q n ∧ 0 ≤ b ∧ b ≤ A.reach q n := by
  constructor
  · rintro ⟨L,c,h⟩
    exact ⟨h.mem.1,h.mem.2.1,h.mem.2.2.1⟩
  rintro ⟨h,hb,hz⟩
  exact ⟨_,_,recover hq h hb hz⟩

theorem prefixes (hq : 0 < q) (h : A.live q n) (i : ℕ) (hi : i ≤ n) :
    A.Plan q i 0 (A.schedule q i 0) (A.profile q i 0) ∧
    ∀ L c, A.Plan q i 0 L c → A.profile q i 0 ≤ c := by
  have he := recover hq (h.shorten hi) le_rfl (h _ hi)
  simp only [value,mul_zero,add_zero] at he
  refine ⟨he,?_⟩
  intro L c h'
  simpa only [value,mul_zero,add_zero] using h'.minimal hq

end Series
end Charge.WW
