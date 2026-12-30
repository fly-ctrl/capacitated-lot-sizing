import Charge.FiniteRun

/-!
A finite instance has no terminal comparison against a future price.
Stock bounds may be absent, measured before demand, or measured after
demand. Convert to Series only for the proof and algorithm, preserving
the physical quantity list, every terminal stock and the actual bill.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

inductive Storage
  | unlimited
  | before (bound : ℝ)
  | after (bound : ℝ)

def Storage.fits (cap : Storage) (incoming final : ℝ) : Prop :=
  match cap with
  | .unlimited => True
  | .before b => incoming ≤ b
  | .after b => final ≤ b

def Storage.convert (cap : Storage) (d produced : ℝ) : ℝ :=
  match cap with
  | .unlimited => produced
  | .before b => b-d
  | .after b => b

/-- Only the values at indices less than n carry data. -/
structure Horizon (n : ℕ) where
  d : ℕ → ℝ
  cap : ℕ → Storage
  f : ℕ → ℝ
  p : ℕ → ℝ
  h : ℕ → ℝ
  m : ℕ → ℕ
  demand : ∀ i < n, 0 ≤ d i
  fee : ∀ i < n, 0 ≤ f i
  ww : ∀ i, i+1 < n → p (i+1) ≤ p i+h i

namespace Horizon
variable {n t j : ℕ} {q b c : ℝ} {S : Horizon n} {L : List ℝ}

def supply (A : Horizon n) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => A.supply q i+A.m i*q

def limit (A : Horizon n) (q : ℝ) (i : ℕ) : ℝ :=
  (A.cap i).convert (A.d i) (A.supply q (i+1))

def bill (A : Horizon n) (q : ℝ) (i : ℕ) (u s : ℝ) : ℝ :=
  (⌈u/q⌉₊ : ℝ)*A.f i+A.p i*u+A.h i*s

inductive Physical (A : Horizon n) (q : ℝ) : ℕ → ℝ → List ℝ → ℝ → Prop
  | nil : A.Physical q 0 0 [] 0
  | step {i x y u a M} : A.Physical q i x M a → i < n →
      x+u=A.d i+y → 0 ≤ u → u ≤ A.m i*q → 0 ≤ y → (A.cap i).fits (x+u) y →
      A.Physical q (i+1) y (u::M) (a+A.bill q i u y)

theorem Physical.upper (v : S.Physical q t b L c) : b ≤ S.supply q t := by
  induction v with
  | nil => exact le_rfl
  | @step i x y u a M _ hi bal _ hiu _ _ ih =>
    rw [supply]
    linarith [S.demand i hi]

theorem capacity {x y d U : ℝ} (cap : Storage)
    (e : x=d+y) (hu : y ≤ U) : cap.fits x y ↔ y ≤ cap.convert d U := by
  cases cap with
  | unlimited => exact ⟨fun _ => hu,fun _ => trivial⟩
  | before b =>
    change x ≤ b ↔ y ≤ b-d
    constructor <;> intro h <;> linarith
  | after b => exact Iff.rfl

/-- A negative effective bound invalidates that entire prefix. -/
theorem reject (bad : S.limit q j < 0) : ¬ S.Physical q (j+1) b L c := by
  intro h
  have a := h.upper
  cases h with
  | step _ _ bal _ _ hy ok =>
    have r := (capacity _ bal a).mp ok
    exact bad.not_ge (hy.trans r)

def series (A : Horizon n) (q : ℝ) : Series where
  d i := if i < n then A.d i else 0
  H i := if i < n then max 0 (A.limit q i) else 0
  f i := if i < n then A.f i else 0
  p i := if i < n then A.p i else A.p (n-1)+A.h (n-1)
  h i := if i < n then A.h i else 0
  m i := if i < n then A.m i else 0
  demand i := by split <;> first | exact A.demand i (by assumption) | exact le_rfl
  bound i := by split <;> first | exact le_max_left _ _ | exact le_rfl
  fee i := by split <;> first | exact A.fee i (by assumption) | exact le_rfl
  ww i := by
    by_cases h : i+1 < n
    · simpa [h, show i < n by omega] using A.ww i h
    by_cases e : i < n
    · simp [e,h,show n-1 = i by omega]
    · simp [h,e]

theorem fee_identity (A : Horizon n) (q : ℝ) {i : ℕ} (e : i<n) (u y : ℝ) :
    (A.series q).amountDue q i u y = A.bill q i u y := by
  simp [Series.amountDue,series,bill,loss,e]

theorem Physical.forward (v : S.Physical q t b L c) :
    (S.series q).Plan q t b L c := by
  induction v with
  | nil => exact .nil
  | @step i x y u a M p hi bal lo hiu nn cap ih =>
    have sup := (Physical.step p hi bal lo hiu nn cap).upper
    have h : y ≤ S.limit q i := (capacity _ bal sup).mp cap
    rw [← fee_identity S q hi]
    exact .step ih (by simpa only [series,if_pos hi] using bal) lo
      (by simpa only [series,if_pos hi] using hiu) nn (by simpa only [series,if_pos hi] using
        (h.trans (le_max_right (0 : ℝ) (S.limit q i))))

def valid (A : Horizon n) (q : ℝ) (t : ℕ) := ∀ i < t, 0 ≤ A.limit q i

theorem backward (v : (S.series q).Plan q t b L c)
    (ht : t ≤ n) (hv : S.valid q t) : S.Physical q t b L c := by
  induction v with
  | nil => exact .nil
  | @step i x y u a M _ bal lo hiu nn cap ih =>
    have hi : i < n := ht
    have h0 := hv i (Nat.lt_succ_self _)
    have h : y ≤ S.limit q i := by simpa only [series,if_pos hi,max_eq_right h0] using cap
    have r := ih (Nat.le_of_succ_le ht) (fun j hj => hv j (by omega))
    have h1 : x+u=S.d i+y := by simpa only [series,if_pos hi] using bal
    have h2 : u ≤ S.m i*q := by simpa only [series,if_pos hi] using hiu
    have h3 : y ≤ S.supply q (i+1) := by
      rw [supply]
      linarith [r.upper,S.demand i hi]
    rw [fee_identity S q hi]
    exact .step r hi h1 lo h2 nn ((capacity _ h1 h3).mpr h)

theorem equivalent (ht : t ≤ n) (hv : S.valid q t) :
    S.Physical q t b L c ↔ (S.series q).Plan q t b L c :=
  ⟨Physical.forward,fun x => backward x ht hv⟩

theorem Physical.admissible (v : S.Physical q t b L c) : S.valid q t := by
  induction v with
  | nil => intro i hi; omega
  | @step i x y u a M p hi bal lo hiu nn cap ih =>
    have sup := (Physical.step p hi bal lo hiu nn cap).upper
    have h : y ≤ S.limit q i := (capacity _ bal sup).mp cap
    intro j hj
    by_cases e : j=i
    · exact e.symm ▸ nn.trans h
    · exact ih _ (by omega)

theorem feasible (hq : 0 < q) (ht : t ≤ n) :
    (∃ M k, S.Physical q t 0 M k) ↔
      S.valid q t ∧ (S.series q).live q t := by
  constructor
  · rintro ⟨M,k,h⟩
    exact ⟨h.admissible,h.forward.mem.1⟩
  rintro ⟨hv,hl⟩
  obtain ⟨M,k,h⟩ := (Series.feasible (A:=S.series q) (q:=q) (n:=t) (b:=0) hq).mpr
    ⟨hl,le_rfl,hl _ le_rfl⟩
  exact ⟨M,k,backward h ht hv⟩

/-- No hypothesis that an optimum is attained. A single feasible witness
    suffices for all earlier empty optima and the finite list size. -/
theorem optimal (hq : 0 < q) (ht : t ≤ n) (v : S.Physical q t b L c) (hj : j ≤ t) :
    let s := Finite.run (S.series q) q j
    S.Physical q j 0 (Stream.unwind q s.trace 0) s.base ∧
      (∀ M k, S.Physical q j 0 M k → s.base ≤ k) ∧
      s.L.length + s.trace.length ≤ 13*j := by
  have h := v.forward.mem.1
  have a := Finite.optimal hq h hj
  exact ⟨backward a.1 (hj.trans ht) (fun i hi => v.admissible i (hi.trans_le hj)),
    fun M k p => a.2 M k p.forward, Finite.space hq (h.shorten hj)⟩

theorem first_failure (hq : 0 < q) (ht : t < n) (v : S.Physical q t b L c) :
    (¬ ∃ M k, S.Physical q (t+1) 0 M k) ↔
     S.limit q t < 0 ∨
     Finite.nextEnd (Finite.run (S.series q) q t) q (Stream.row (S.series q) t) < 0 := by
  have e := Finite.stop hq v.forward.mem.1
  rw [e]
  constructor
  · intro h
    by_cases w : S.limit q t < 0
    · exact Or.inl w
    right
    rintro ⟨M,k,p⟩
    apply h
    refine ⟨M,k,backward p ht ?_⟩
    intro i hi
    by_cases eq : i=t
    · subst i; exact le_of_not_gt w
    exact v.admissible i (by omega)
  rintro (bad|bad) ⟨M,k,p⟩
  · exact reject bad p
  · exact bad ⟨M,k,p.forward⟩

/-- With the separate physical bound u ≤ q, the smallest permission
    is binary. A natural-valued activation cannot improve its fee. -/
theorem activation {u f : ℝ} (hq : 0 < q) (hu : 0 ≤ u) (h : u ≤ q) (hf : 0 ≤ f) :
    ⌈u/q⌉₊ = (if 0 < u then 1 else 0 : ℕ) ∧
    (∀ y : ℕ, u ≤ y*q → (⌈u/q⌉₊ : ℝ)*f ≤ y*f) := by
  have r : ⌈u/q⌉₊ = loss q 0 u := by simp [loss]
  rw [r]
  constructor
  · by_cases e : 0 < u
    · have lt : loss q 0 u ≠ 0 := mt (loss_zero hq _ _).mp e.not_ge
      have hi : loss q 0 u ≤ 1 := (loss_le hq _ _ _).mpr (by simpa using h)
      rw [if_pos e]
      omega
    have eq : u=0 := le_antisymm (le_of_not_gt e) hu
    rw [if_neg e]
    exact (loss_zero hq _ _).mpr eq.le
  · intro y a
    have v := (loss_le hq 0 u y).mpr (by simpa using a)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) hf

end Horizon
end Charge.WW
