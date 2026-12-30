import Charge.Mixed

/-! A stream of physical rows, delayed normalization and an actual reverse
    trace. No later price or earlier profile appears in the stored decisions.
    Frames and their cutoff queries still denote mathematical functions. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Stream

structure Period where
  d : ℝ
  H : ℝ
  f : ℝ
  p : ℝ
  h : ℝ
  m : ℕ

structure Decision where
  d : ℝ
  t : ℝ
  m : ℕ

structure Raw where
  frame : Frame
  previous : Option ℝ
  trace : List Decision

def initial : Raw := ⟨⟨0, 0, fun _ => 0⟩, none, []⟩

def prepare (r : Raw) (q p : ℝ) : Frame :=
  match r.previous with
  | none => r.frame
  | some a =>
      { r.frame with P := fun b => r.frame.P b + (a-p)*min q (max 0 (min b r.frame.Z)) }

def append (r : Raw) (q : ℝ) (i : Period) : Raw :=
  let S := prepare r q i.p
  let t := if i.m = 0 then S.Z else S.readCut i.f
  ⟨S.advance q i.d i.H i.f i.p 0 i.m,
    some (i.p+i.h), ⟨i.d,t,i.m⟩ :: r.trace⟩

def nextEnd (r : Raw) (q : ℝ) (i : Period) :=
  min i.H (r.frame.Z+i.m*q-i.d)

def unwind (q : ℝ) : List Decision → ℝ → List ℝ
  | [], _ => []
  | i::xs, b =>
      let x := i.d+b
      let y := rest q i.t i.m x
      (x-y) :: unwind q xs y

def row (A : Series) (i : ℕ) : Period :=
  ⟨A.d i,A.H i,A.f i,A.p i,A.h i,A.m i⟩

def run (A : Series) (q : ℝ) : ℕ → Raw
  | 0 => initial
  | n+1 => append (run A q n) q (row A n)

variable {A : Series} {q b : ℝ} {i n : ℕ}

theorem prepare_fields (r : Raw) (q p : ℝ) :
    (prepare r q p).Z = r.frame.Z ∧ (prepare r q p).base = r.frame.base := by
  unfold prepare
  cases r.previous <;> exact ⟨rfl,rfl⟩

theorem append_prepared (r : Raw) (q p : ℝ) (j : Period) :
    prepare (append r q j) q p =
      (prepare r q j.p).advance q j.d j.H j.f j.p (j.p+j.h-p) j.m := by
  simp [append,prepare,Frame.advance,inject]
  rfl

theorem prepared (A : Series) (q : ℝ) (n : ℕ) :
    prepare (run A q n) q (A.p n) = A.state q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,append_prepared,Series.state]
    dsimp only [row]
    rw [ih]

theorem base (A : Series) (q : ℝ) (n : ℕ) :
    (run A q n).frame.base = (A.state q n).base := by
  rw [← prepared]
  exact (prepare_fields _ _ _).2.symm

theorem reach (A : Series) (q : ℝ) (n : ℕ) :
    (run A q n).frame.Z = A.reach q n := by
  rw [← Series.state_reach,← prepared]
  exact (prepare_fields _ _ _).1.symm

theorem stop (hq : 0 < q) (h : A.live q n) :
    nextEnd (run A q n) q (row A n) < 0 ↔
      ¬ ∃ L c, A.Plan q (n+1) 0 L c := by
  rw [Series.feasible hq]
  have eq : nextEnd (run A q n) q (row A n) = A.reach q (n+1) := by
    simp [nextEnd,row,reach,Series.reach]
  rw [eq]
  constructor
  · intro he hv
    exact (not_le.mpr he) hv.2.2
  intro he
  by_contra! hh
  apply he
  refine ⟨?_,le_rfl,hh⟩
  intro j hj
  rcases eq_or_lt_of_le hj with hj'|hj'
  · exact hj'.symm ▸ hh
  exact h j (by omega)

theorem ignores_zero (q x t z : ℝ) (m : ℕ) :
    rest q (if m = 0 then z else t) m x = rest q t m x := by
  by_cases hm : m = 0
  · simp [hm,rest,pick]
  simp [hm]

theorem traceback (A : Series) (q : ℝ) (n : ℕ) (b : ℝ) :
    unwind q (run A q n).trace b = A.recoverTrace q n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [run,Series.recoverTrace]
    dsimp only [append,row,unwind]
    rw [prepared,ignores_zero,ih]

theorem trace_length (A : Series) (q : ℝ) (n : ℕ) :
    (run A q n).trace.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,append,List.length_cons,ih]

/-- Each prefix is considered at its own horizon, with its own stored state. -/
theorem optimal (hq : 0 < q) (h : A.live q n) (hi : i ≤ n) :
    A.Plan q i 0 (unwind q (run A q i).trace 0) (run A q i).frame.base ∧
    ∀ L c, A.Plan q i 0 L c → (run A q i).frame.base ≤ c := by
  rw [base,traceback]
  exact Series.optimized hq h i hi

/-- Equality of input rows through n implies identical stored information,
    without any condition on the price in row n (zero-based). -/
theorem causal {B : Series} (h : ∀ i < n, row A i = row B i) :
    run A q n = run B q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (fun j hj => h j (by omega)),h n (by omega)]

end Charge.WW.Stream
