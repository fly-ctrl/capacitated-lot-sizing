import Charge.Point

/-!
Continuous production, up to m identical batches per period.
All functions live on a left ray. Before zero a value profile is constant.
A left-limit witness suffices in place of a topological library.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

def delta (q : ℝ) (g : ℝ → ℝ) (x : ℝ) := g x - g (x-q)

structure Shape (q Z : ℝ) (g : ℝ → ℝ) : Prop where
  pos : 0 ≤ Z
  back : ∀ {x}, x ≤ 0 → g x = g 0
  mono : ∀ {x y}, x ≤ y → y ≤ Z → g x ≤ g y
  left : ∀ {x u}, x ≤ Z → u < g x → ∃ y < x, u < g y
  inc : ∀ {x y}, x ≤ y → y ≤ Z → delta q g x ≤ delta q g y

def threshold (q Z f : ℝ) (g : ℝ → ℝ) :=
  sSup {x | x ≤ Z ∧ delta q g x ≤ f}

structure Cut (q Z f t : ℝ) (g : ℝ → ℝ) : Prop where
  nn : 0 ≤ t
  le : t ≤ Z
  classifies : ∀ {x}, x ≤ Z → (x ≤ t ↔ delta q g x ≤ f)

variable {q Z f t x y : ℝ} {g : ℝ → ℝ} {m j : ℕ}

theorem Shape.delta_left (V : Shape q Z g) (hq : 0 < q) {u : ℝ}
    (hx : x ≤ Z) (hu : u < delta q g x) : ∃ y < x, u < delta q g y := by
  obtain ⟨y,hy,hi⟩ := V.left hx (show u+g (x-q) < g x by unfold delta at hu; linarith)
  have hh := V.mono (show y-q ≤ x-q by linarith) (by linarith)
  exact ⟨y,hy,by unfold delta; linarith⟩

theorem Shape.cut (V : Shape q Z g) (hq : 0 < q) (hf : 0 ≤ f) :
    Cut q Z f (threshold q Z f g) g := by
  let S := {x | x ≤ Z ∧ delta q g x ≤ f}
  have zero : (0 : ℝ) ∈ S := by
    refine ⟨V.pos,?_⟩
    rw [delta, V.back (show 0-q ≤ 0 by linarith), sub_self]
    exact hf
  have bounded : ∀ z ∈ S, z ≤ Z := fun _ h => h.1
  have hz : sSup S ≤ Z := csSup_le ⟨0,zero⟩ bounded
  have closed : delta q g (sSup S) ≤ f := by
    by_contra! h
    obtain ⟨y,hy,hs⟩ := V.delta_left hq hz h
    apply hy.not_ge
    refine csSup_le ⟨0,zero⟩ ?_
    intro z h
    by_contra! hz'
    exact hs.not_ge ((V.inc hz'.le h.1).trans h.2)
  refine ⟨le_csSup ⟨Z,bounded⟩ zero,hz,?_⟩
  intro x hx
  constructor
  · intro ha
    exact (V.inc ha hz).trans closed
  · intro ha
    exact le_csSup (s := S) ⟨Z,bounded⟩ ⟨hx,ha⟩

def pick (q t : ℝ) (m : ℕ) (x : ℝ) : ℕ := min m (loss q t x)

def batch (q f t : ℝ) (g : ℝ → ℝ) (m : ℕ) (x : ℝ) :=
  let j : ℝ := pick q t m x
  j*f+g (x-j*q)

theorem pick_le (q t x : ℝ) (m : ℕ) : pick q t m x ≤ m := min_le_left _ _

theorem remainder_le (hq : 0 < q) (ct : t ≤ Z) (hx : x ≤ Z+m*q) :
    x - pick q t m x * q ≤ Z := by
  unfold pick
  rcases le_total m (loss q t x) with h|h
  · rw [min_eq_left h]
    linarith
  rw [min_eq_right h]
  linarith [reached hq t x]

@[simp] theorem batch_zero (q f t : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    batch q f t g 0 x = g x := by simp [batch,pick]

theorem batch_skip (hq : 0 < q) (f : ℝ) (g : ℝ → ℝ) (m : ℕ) (hx : x ≤ t) :
    batch q f t g m x = g x := by
  simp [batch,pick,(loss_zero hq t x).mpr hx]

theorem batch_take (hq : 0 < q) (f : ℝ) (g : ℝ → ℝ) (m : ℕ) (hx : t < x) :
    batch q f t g (m+1) x = f + batch q f t g m (x-q) := by
  have eq : loss q t x = loss q t (x-q)+1 := by
    simpa only [sub_add_cancel] using
      (loss_succ hq (show t < x-q+q by linarith))
  have p : pick q t (m+1) x = pick q t m (x-q)+1 := by
    unfold pick
    omega
  simp only [batch,p,Nat.cast_add,Nat.cast_one]
  rw [show x-((pick q t m (x-q) : ℝ)+1)*q = x-q-pick q t m (x-q)*q by ring]
  ring

theorem batch_lower (hq : 0 < q) (C : Cut q Z f t g)
    (hj : j ≤ m) (hx : x - (j:ℝ)*q ≤ Z) :
    batch q f t g m x ≤ j*f+g (x-j*q) := by
  induction m generalizing j x with
  | zero =>
    have hj' : j = 0 := by omega
    simp [hj']
  | succ m ih =>
    cases j with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,sub_zero,zero_add] at hx ⊢
      rcases le_or_gt x t with h|h
      · rw [batch_skip hq _ _ _ h]
      rw [batch_take hq _ _ _ h]
      have hi := ih (j := 0) (x := x-q) (Nat.zero_le _) (by simp; linarith)
      simp at hi
      have he := mt (C.classifies hx).mpr h.not_ge
      unfold delta at he
      linarith
    | succ j =>
      have hb : x-q - j*q ≤ Z := by
        push_cast at hx
        linarith
      have hi := ih (j := j) (x := x-q) (by omega) hb
      push_cast
      rw [show x-((j:ℝ)+1)*q = x-q-j*q by ring]
      rcases le_or_gt x t with h|h
      · rw [batch_skip hq _ _ _ h]
        rw [batch_skip hq _ _ _ (show x-q ≤ t by linarith)] at hi
        have he := (C.classifies (h.trans C.le)).mp h
        unfold delta at he
        linarith
      rw [batch_take hq _ _ _ h]
      linarith


/-- The improvement from allowing the last batch is exactly the translated excess. -/
theorem batch_extra (hq : 0 < q) (C : Cut q Z f t g) (hx : x ≤ Z+m*q) :
    batch q f t g m x - batch q f t g (m+1) x =
      max 0 (delta q g (x-m*q)-f) := by
  rcases le_or_gt (x-m*q) t with h|h
  · have hl : loss q t x ≤ m := (loss_le hq t x m).mpr (by linarith)
    have ha := (C.classifies (h.trans C.le)).mp h
    simp [batch,pick,min_eq_right hl,min_eq_right (Nat.le_succ_of_le hl),
      max_eq_left (sub_nonpos.mpr ha)]
  have hl : m < loss q t x := lt_of_not_ge (by rw [loss_le hq]; linarith)
  have ha := mt (C.classifies (show x-m*q ≤ Z by linarith)).mpr h.not_ge
  have hb : 0 ≤ delta q g (x-m*q)-f := sub_nonneg.mpr (le_of_not_ge ha)
  simp only [batch,pick,min_eq_left hl.le,min_eq_left (Nat.succ_le_of_lt hl),
    Nat.cast_succ,max_eq_right hb]
  unfold delta
  rw [show x-((m:ℝ)+1)*q = x-m*q-q by ring]
  ring

def first (q Z f : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  if x ≤ Z then min (delta q g x) f else f

theorem Cut.before (C : Cut q Z f t g) (hx : x ≤ t) :
    first q Z f g x = delta q g x := by
  have hZ := hx.trans C.le
  rw [first,if_pos hZ,min_eq_left ((C.classifies hZ).mp hx)]

theorem Cut.after (C : Cut q Z f t g) (hx : t < x) :
    first q Z f g x = f := by
  unfold first
  split
  next h => exact min_eq_right (le_of_not_ge (mt (C.classifies h).mpr hx.not_ge))
  exact rfl

/-- Full mixed update. No induction over discretized quantities. -/
theorem batch_delta (hq : 0 < q) (C : Cut q Z f t g) (hx : x ≤ Z+m*q) :
    delta q (batch q f t g m) x = first q Z f g x +
      max 0 (delta q g (x-m*q)-f) := by
  rcases le_or_gt x t with h|h
  · have hh : x-m*q ≤ t := (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hq.le)).trans h
    have ha := (C.classifies (hh.trans C.le)).mp hh
    rw [delta, batch_skip hq _ _ _ h, batch_skip hq _ _ _ (show x-q ≤ t by linarith),
       C.before h,max_eq_left (sub_nonpos.mpr ha),add_zero,delta]
  rw [C.after h]
  cases m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero,add_zero] at hx ⊢
    have he := mt (C.classifies hx).mpr h.not_ge
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge he)),delta,batch_zero,batch_zero,delta]
    ring
  | succ m =>
    push_cast at hx ⊢
    have hu := batch_extra hq C (m := m) (x := x-q) (by linarith)
    rw [delta,batch_take hq _ _ _ h,show x-((m:ℝ)+1)*q = x-q-m*q by ring,← hu]
    ring

theorem batch_mono (hq : 0 < q) (C : Cut q Z f t g) (V : Shape q Z g)
    (h : x ≤ y) (hy : y ≤ Z+m*q) : batch q f t g m x ≤ batch q f t g m y := by
  have ha := remainder_le hq C.le hy
  have hb := batch_lower hq C (pick_le q t y m)
    (show x-pick q t m y*q ≤ Z by linarith)
  exact hb.trans (add_le_add (le_refl _) (V.mono (by linarith) ha))

theorem batch_left (hq : 0 < q) (C : Cut q Z f t g) (V : Shape q Z g) {u : ℝ}
    (hx : x ≤ Z+m*q) (hu : u < batch q f t g m x) :
    ∃ y < x, u < batch q f t g m y := by
  induction m generalizing x u with
  | zero =>
    simp at hx hu ⊢
    exact V.left hx hu
  | succ m ih =>
    rcases le_or_gt x t with h|h
    · rw [batch_skip hq _ _ _ h] at hu
      obtain ⟨y,hy,hi⟩ := V.left (h.trans C.le) hu
      exact ⟨y,hy,by rw [batch_skip hq _ _ _ (hy.le.trans h)]; exact hi⟩
    rw [batch_take hq _ _ _ h] at hu
    push_cast at hx
    obtain ⟨z,hz,hi⟩ := ih (x := x-q) (u := u-f) (by linarith) (by linarith)
    let y := max (z+q) ((x+t)/2)
    have hy : y < x := max_lt (by linarith) (by linarith)
    have ht : t < y := lt_of_lt_of_le (by linarith : t < (x+t)/2) (le_max_right _ _)
    have hp : z ≤ y-q := by linarith [show z+q ≤ y from le_max_left _ _]
    refine ⟨y,hy,?_⟩
    rw [batch_take hq _ _ _ ht]
    linarith [batch_mono hq C V (m := m) hp (by linarith)]

theorem Shape.batch (V : Shape q Z g) (hq : 0 < q) (C : Cut q Z f t g) (m : ℕ) :
    Shape q (Z+m*q) (WW.batch q f t g m) where
  pos := add_nonneg V.pos (mul_nonneg (Nat.cast_nonneg _) hq.le)
  back := by
    intro x hx
    rw [batch_skip hq _ _ _ (hx.trans C.nn),batch_skip hq _ _ _ C.nn,V.back hx]
  mono := fun h hy => batch_mono hq C V h hy
  left := fun h hu => batch_left hq C V h hu
  inc := by
    intro x y h hy
    rw [batch_delta hq C (h.trans hy),batch_delta hq C hy]
    apply add_le_add
    · unfold first
      by_cases hZ : y ≤ Z
      · rw [if_pos hZ, if_pos (h.trans hZ)]
        exact min_le_min_right _ (V.inc h hZ)
      rw [if_neg hZ]
      split
      · exact min_le_right _ _
      exact le_rfl
    exact max_le_max_left _ (sub_le_sub
        (V.inc (show x-m*q ≤ y-m*q by linarith) (by linarith)) (le_refl f))

end Charge.WW
