import Charge.FiniteRun

/-!
Discarding the upper bound on the reversed order would change this result.
The charge on the current starting stock is the holding charge on the
previous ending stock in reverse chronology. Only whole horizons are reversed.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Discount

def rate (p K : ℝ) := K-p
def reduced (p K f q : ℝ) := rate p K - f/q

def buy (p K f q v : ℝ) :=
  if v < q then rate p K*v else reduced p K f q*v

def gap (q : ℝ) (L : List ℝ) := L.map (fun u => q-u)

def adjust (A : Series) (q K : ℝ) (i : ℕ) :=
  A.p i*q + A.f i - K*(q-A.d i)

def shift (A : Series) (q K : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => shift A q K i + adjust A q K i

/-- Read most recent physical period first. Its reversed order is made
    from starting stock X, and the remaining reverse path starts at Y. -/
inductive Orders (A : Series) (q K : ℝ) : ℕ → ℝ → List ℝ → ℝ → Prop
  | nil : Orders A q K 0 0 [] 0
  | step {i X Y v M c} : Orders A q K i Y M c →
      X+v=q-A.d i+Y → 0 ≤ v → v ≤ q → 0 ≤ X → X ≤ A.H i →
      Orders A q K (i+1) X (v::M) (c+buy (A.p i) K (A.f i) q v+A.h i*X)

structure Assumes (A : Series) (q : ℝ) : Prop where
  pos : 0 < q
  one : ∀ i, A.m i = 1
  fits : ∀ i, A.d i ≤ q

variable {A : Series} {q X Y u v K k : ℝ} {i n : ℕ} {L : List ℝ}

theorem rates (h : Assumes A q) (K : ℝ) (i : ℕ) :
    0 ≤ q-A.d i ∧ q-A.d i ≤ q ∧ reduced (A.p i) K (A.f i) q ≤ rate (A.p i) K ∧
    rate (A.p i) K ≤ rate (A.p (i+1)) K + A.h i := by
  refine ⟨sub_nonneg.mpr (h.fits i),sub_le_self _ (A.demand i),?_,?_⟩
  · exact sub_le_self _ (div_nonneg (A.fee i) h.pos.le)
  unfold rate
  linarith [A.ww i]

theorem complement (q : ℝ) (L : List ℝ) : gap q (gap q L) = L := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    change (q-(q-u))::gap q (gap q L) = _
    rw [ih,sub_sub_cancel]

theorem local_bill (h : Assumes A q) (hu : 0 ≤ u) (hu' : u ≤ q)
    (bal : Y+u=A.d i+X) (K : ℝ) :
    A.amountDue q i u X = buy (A.p i) K (A.f i) q (q-u)+A.h i*X+
      adjust A q K i + K*(X-Y) := by
  rw [Series.amountDue,buy,adjust]
  rcases hu.eq_or_lt with e|e
  · subst u
    rw [(loss_zero h.pos 0 0).mpr le_rfl,sub_zero,if_neg (lt_irrefl q),reduced,rate,
      sub_mul,div_mul_cancel₀ _ h.pos.ne']
    simp only [Nat.cast_zero]
    rw [show Y = A.d i+X by simpa using bal]
    ring
  have count : loss q 0 u = 1 := by
    have lo := mt (loss_zero h.pos 0 u).mp e.not_ge
    have hi := (loss_le h.pos 0 u 1).mpr (by simpa)
    omega
  rw [count,Nat.cast_one,if_pos (by linarith : q-u<q),rate,
      show Y = A.d i+X-u by linarith]
  ring

theorem reverse_plan (h : Assumes A q) (K : ℝ) (g : A.Plan q n X L k) :
    Orders A q K n X (gap q L) (k-shift A q K n-K*X) := by
  induction g with
  | nil => simpa [shift,gap] using (Orders.nil (A:=A) (q:=q) (K:=K))
  | @step t y x z c M _ b lo hi a d ih =>
    rw [h.one,Nat.cast_one,one_mul] at hi
    have r := Orders.step (i:=t) (v:=q-z) ih (by linarith) (sub_nonneg.mpr hi)
      (sub_le_self q lo) a d
    rw [local_bill h lo hi b K,shift]
    convert r using 1
    · rfl
    ring

theorem forward_plan (h : Assumes A q) (g : Orders A q K n X L k) :
    A.Plan q n X (gap q L) (k+shift A q K n+K*X) := by
  induction g with
  | nil => simpa [shift,gap] using (Series.Plan.nil (A:=A) (q:=q))
  | @step t x y z M c _ b lo hi a d ih =>
    have bal : y+(q-z) = A.d t+x := by linarith
    have cap := sub_le_self q lo
    have u := local_bill h (sub_nonneg.mpr hi) cap bal K
    rw [sub_sub_cancel] at u
    have r := Series.Plan.step ih bal (sub_nonneg.mpr hi)
      (by rw [h.one,Nat.cast_one,one_mul]; exact cap) a d
    rw [u] at r
    rw [shift]
    convert r using 1
    · rfl
    ring

theorem optimum (h : Assumes A q) (K : ℝ) (live : A.live q n) :
    let s := Finite.run A q n
    let xs := gap q (Stream.unwind q s.trace 0)
    let v := s.base - shift A q K n
    Orders A q K n 0 xs v ∧ ∀ U c, Orders A q K n 0 U c → v ≤ c := by
  have g := Finite.optimal h.pos live le_rfl
  refine ⟨by simpa using reverse_plan h K g.1,?_⟩
  intro U c l
  have u := g.2 _ _ (forward_plan h l)
  simp only [mul_zero,add_zero] at u
  exact sub_le_iff_le_add.mpr u

end Charge.WW.Discount
