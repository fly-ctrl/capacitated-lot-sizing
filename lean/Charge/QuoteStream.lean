import Charge.QuoteRun

/-!
Read at most three values of a nondecreasing total tariff on receipt
of each period. Store a function in actual cost units and defer
normalization until the next observed unit price. No future data or
further tariff queries are needed to reconstruct any chosen prefix.
The state has a function field. This is not the packed deque program.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Quote.Data

structure Request where
  d : ℝ
  H : ℝ
  m : ℕ
  p : ℝ
  h : ℝ
  prices : Three

def ask (B : Data) (q : ℝ) (i : ℕ) : Request :=
  ⟨B.A.d i,B.A.H i,B.A.m i,B.A.p i,B.A.h i,
   sample q (B.A.d i) (B.A.m i) (B.P i)⟩

structure Pending where
  Z : ℝ
  actual : Store

def Pending.view (r : Pending) (p : ℝ) : Store :=
  -- The initial profile is zero on the whole line by convention.
  ⟨fun x => if r.actual.trace.isEmpty then r.actual.g x
            else r.actual.g x - p*max 0 x,r.actual.trace⟩

def Pending.advance (r : Pending) (q : ℝ) (a : Request) : Pending :=
  ⟨min a.H (r.Z+a.m*q-a.d),
    extend (r.view a.p) q a.d r.Z a.p a.h 0 a.m a.prices⟩

def online (B : Data) (q : ℝ) : ℕ → Pending
  | 0 => ⟨0,⟨fun _ => 0, []⟩⟩
  | i+1 => (B.online q i).advance q (B.ask q i)

theorem causal {B C : Data} {q : ℝ} {n : ℕ}
    (h : ∀ i < n, B.ask q i = C.ask q i) :
    B.online q n = C.online q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [online,online,h n (by omega),ih (fun i hi => h i (by omega))]

theorem normalization (r : Pending) (q p : ℝ) (a : Request) :
    (r.advance q a).view p =
      extend (r.view a.p) q a.d r.Z a.p a.h p a.m a.prices := by
  unfold Pending.advance Pending.view extend
  dsimp only
  congr 1
  funext x
  rw [if_neg (by simp)]
  unfold tilt
  ring

theorem match_run (B : Data) (q : ℝ) (n : ℕ) :
    (B.online q n).Z = B.A.reach q n ∧
    (B.online q n).view (B.A.p n) = B.run q n := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    simp [online,run,Pending.view]
  | succ i ih =>
    rw [online,normalization,run]
    refine ⟨?_,?_⟩
    · simp only [Pending.advance,ask,Series.reach,ih.1]
    · dsimp only [ask]
      rw [ih.1,ih.2]

theorem optimal_online {B : Data} {q : ℝ} {i n : ℕ} (hq : 0 < q)
    (h : B.A.live q n) (hh : B.narrow q n) (hi : i ≤ n) :
    let r := B.online q i
    B.Plan q i 0 (unwind q r.actual.trace 0) (r.actual.g 0) ∧
      (∀ L c, B.Plan q i 0 L c → r.actual.g 0 ≤ c) ∧
      r.actual.trace.length = i := by
  have v := optimized hq h hh hi
  have e := trace_length B q i
  rw [← (match_run B q i).2] at v e
  simp only [Pending.view,max_self,mul_zero,sub_zero,ite_self] at v e
  exact ⟨v.1,v.2,e⟩

end Charge.WW.Quote.Data
