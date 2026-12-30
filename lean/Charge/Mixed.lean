import Charge.BatchPlan

/-!
A mixed nonnegative measure is specified by its cumulative mass on
half-open prefixes. No separability assumption or numerical discretization.
This file proves the mathematical operations on that cumulative function.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

abbrev Mass := ℝ → ℝ

/-- Retain the first f, insert a shortfall at Z, translate excess through m rows. -/
def offer (q Z f : ℝ) (m : ℕ) (P : Mass) (x : ℝ) :=
  (if x ≤ Z then min (P x) f else f) + max 0 (P (x-m*q) - f)

/-- Finite specification of a whole-row debit, expressed by q-spaced probes. -/
def debit (q : ℝ) (P : Mass) : ℕ → ℝ → ℝ
  | 0,_ => 0
  | j+1,x => P x + debit q P j (x-q)

def width (q D : ℝ) := loss q 0 D + 1

/-- For a prefix shorter than q count all disjoint preimages of that prefix.
    Longer prefixes contain all the mass that moved. -/
def folded (q D : ℝ) (P : Mass) (b : ℝ) :=
  if q ≤ b then P (D+b)
  else debit q P (width q D) (D+max 0 b) - debit q P (width q D) D

def inject (q D H a : ℝ) (P : Mass) (b : ℝ) :=
  let y := min b H
  folded q D P y + a*min q (max 0 y)

def cumulative (q Z : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  delta q g (min x Z)

variable {q Z f t x D H a c : ℝ} {g : ℝ → ℝ} {m : ℕ} {P : Mass}

theorem offer_ok (hq : 0 < q) (C : Cut q Z f t g) (hx : x ≤ Z+m*q) :
    offer q Z f m (cumulative q Z g) x = delta q (batch q f t g m) x := by
  rw [batch_delta hq C hx,offer,first,cumulative,cumulative,
    min_eq_left (show x-m*q ≤ Z by linarith)]
  split
  next h => rw [min_eq_left h]
  rfl

theorem debit_eq (hq : 0 < q) (hp : ∀ y ≤ Z, P y = delta q g y)
    (hx : x ≤ Z) (k : ℕ) :
    debit q P k x = g x - g (x-k*q) := by
  induction k generalizing x with
  | zero => simp [debit]
  | succ k ih =>
    rw [debit,hp x hx,ih (x := x-q) (by linarith),delta]
    push_cast
    rw [show x-((k:ℝ)+1)*q = x-q-k*q by ring]
    ring

theorem debit_origin (hq : 0 < q) (V : Shape q Z g)
    (hp : ∀ y ≤ Z, P y = delta q g y) (hx : x ≤ Z) (hb : x ≤ D+q) :
    debit q P (width q D) x = g x - g 0 := by
  have hi : x - width q D*q ≤ 0 := by
    unfold width
    push_cast
    linarith [reached hq 0 D]
  rw [debit_eq hq hp hx,V.back hi]

theorem fold_ok (hq : 0 < q) (V : Shape q Z g)
    (hp : ∀ y ≤ Z, P y = delta q g y) (hx : D+max 0 x ≤ Z) :
    folded q D P x = g (D+max 0 x)-g (D+max 0 (x-q)) := by
  unfold folded
  split
  next h =>
    rw [max_eq_right (hq.le.trans h)] at hx ⊢
    rw [hp _ hx,delta,max_eq_right (sub_nonneg.mpr h),← add_sub_assoc]
  next h =>
    have hu : D ≤ Z := by linarith [le_max_left (0:ℝ) x]
    have hl := max_le hq.le (le_of_not_ge h)
    rw [debit_origin hq V hp hx (by linarith), debit_origin hq V hp hu (by linarith),
      max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),add_zero]
    ring

theorem inject_ok (hq : 0 < q) (V : Shape q Z g)
    (hp : ∀ y ≤ Z, P y = delta q g y) (hn : 0 ≤ H) (he : D+H ≤ Z) (a c : ℝ) :
    inject q D H a P = cumulative q H (tilt g D a c) := by
  funext b
  have hl : D+max 0 (min b H) ≤ Z :=
    (add_le_add le_rfl (max_le hn (min_le_right _ _))).trans he
  rw [inject,cumulative,tilt_delta _ _ _ _ hq]
  exact congrArg (· + a * min q (max 0 (min b H))) (fold_ok hq V hp hl)

structure Frame where
  Z : ℝ
  base : ℝ
  P : Mass

def Frame.advance (S : Frame) (q D H f p a : ℝ) (m : ℕ) : Frame :=
  let endStock := min H (S.Z+m*q-D)
  let upd := offer q S.Z f m S.P
  ⟨endStock, S.base+p*D+debit q upd (width q D) D, inject q D endStock a upd⟩

def Frame.readCut (S : Frame) (f : ℝ) := sSup {x | x ≤ S.Z ∧ S.P x ≤ f}

theorem read_ok (q Z f : ℝ) (g : ℝ → ℝ) :
    (Frame.mk Z (g 0) (cumulative q Z g)).readCut f = threshold q Z f g := by
  unfold Frame.readCut threshold
  congr 1
  ext x
  change (x ≤ Z ∧ cumulative q Z g x ≤ f) ↔ x ≤ Z ∧ delta q g x ≤ f
  by_cases h : x ≤ Z
  · rw [cumulative,min_eq_left h]
  simp [h]

theorem advance_ok (hq : 0 < q) (V : Shape q Z g) (C : Cut q Z f t g)
    (he : 0 ≤ min H (Z+m*q-D)) (p a : ℝ) :
    let out := min H (Z+m*q-D)
    let next := tilt (batch q f t g m) D a (p*D)
    (Frame.mk Z (g 0) (cumulative q Z g)).advance q D H f p a m =
      ⟨out, next 0, cumulative q out next⟩ := by
  let upd := offer q Z f m (cumulative q Z g)
  have hg := V.batch hq C m
  have hh : D+min H (Z+m*q-D) ≤ Z+m*q := by linarith [min_le_right H (Z+m*q-D)]
  have hp : ∀ y ≤ Z+m*q, upd y = delta q (batch q f t g m) y :=
    fun _ hy => offer_ok hq C hy
  have hi := inject_ok hq hg hp he hh a (p*D)
  have hc := debit_origin hq hg hp (x := D) (D := D) (by linarith) (by linarith)
  rw [batch_skip hq _ _ _ C.nn] at hc
  dsimp only [Frame.advance]
  rw [tilt_neg _ _ _ _ (le_refl (0:ℝ)),← hi]
  congr 1
  change g 0+p*D+debit q upd (width q D) D = _
  linarith

namespace Series
def state (A : Series) (q : ℝ) : ℕ → Frame
  | 0 => ⟨0,0,fun _ => 0⟩
  | n+1 => (A.state q n).advance q (A.d n) (A.H n) (A.f n) (A.p n)
      (A.p n+A.h n-A.p (n+1)) (A.m n)

/-- Only the trace containing one threshold per successful step is used here. -/
def recoverTrace (A : Series) (q : ℝ) : ℕ → ℝ → List ℝ
  | 0,_ => []
  | i+1,b =>
    let x := A.d i + b
    let t := (A.state q i).readCut (A.f i)
    let y := rest q t (A.m i) x
    (x-y) :: A.recoverTrace q i y

variable {A : Series} {n : ℕ}

theorem state_reach (A : Series) (q : ℝ) (n : ℕ) :
    (A.state q n).Z = A.reach q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state,Frame.advance,reach,ih]

theorem state_ok (hq : 0 < q) (h : A.live q n) :
    A.state q n =
      ⟨A.reach q n,A.profile q n 0,cumulative q (A.reach q n) (A.profile q n)⟩ := by
  induction n with
  | zero =>
    simp [state,profile,reach]
    funext x
    simp [cumulative,delta]
  | succ n ih =>
    have hl := h.shorten (Nat.le_succ n)
    rw [state,ih hl,reach,profile]
    exact advance_ok hq (hl.shape hq) (hl.cut hq) (h _ le_rfl) _ _

theorem trace_ok (hq : 0 < q) (h : A.live q n) (b : ℝ) :
    A.recoverTrace q n b = A.schedule q n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    have hl := h.shorten (Nat.le_succ n)
    simp only [recoverTrace,schedule,state_ok hq hl,read_ok,pivot,ih hl]

theorem optimized (hq : 0 < q) (h : A.live q n) (i : ℕ) (hi : i ≤ n) :
    A.Plan q i 0 (A.recoverTrace q i 0) (A.state q i).base ∧
    ∀ L c, A.Plan q i 0 L c → (A.state q i).base ≤ c := by
  rw [state_ok hq (h.shorten hi),trace_ok hq (h.shorten hi)]
  exact prefixes hq h i hi

end Series
end Charge.WW
