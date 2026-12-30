import Charge.Step

/-! End-to-end correctness against binary plays. Recorded cuts suffice
to reconstruct an optimum for any admissible terminal bound. -/
set_option autoImplicit false
noncomputable section
namespace Charge

structure Trace where
  deadline : ℝ
  pivot : Option ℝ

structure State where
  labels : Bag
  trace : List Trace

def run (q : ℝ) (A : Input) : ℕ → State
  | 0 => ⟨[],[]⟩
  | n+1 =>
      let a := run q A n
      ⟨step q n (A n) a.labels, ⟨(A n).d,cut q n (A n) a.labels⟩::a.trace⟩

def back (q : ℝ) : List Trace → ℝ → List Bool
  | [], _ => []
  | a::as, x =>
      let y := min x a.deadline
      if hit a.pivot y then true::back q as (y-q) else false::back q as y

/-- Independent feasibility semantics. Decisions are stored newest first. -/
inductive Play (q : ℝ) (A : Input) (t₀ : ℝ) : ℕ → List Bool → ℝ → ℝ → Prop
  | start : Play q A t₀ 0 [] t₀ 0
  | skip {n b t z} (old : Play q A t₀ n b t z)
      (fit : max t (A n).r ≤ (A n).d) :
      Play q A t₀ (n+1) (false::b) (max t (A n).r) z
  | take {n b t z} (old : Play q A t₀ n b t z)
      (fit : max t (A n).r + q ≤ (A n).d) :
      Play q A t₀ (n+1) (true::b) (max t (A n).r + q) (z+(A n).w)

def Bound (A : Input) (t₀ : ℝ) (n : ℕ) (x : ℝ) :=
  t₀ ≤ x ∧ ∀ j, j < n → (A j).r ≤ x

variable {A : Input} {n : ℕ} {q t₀ x t z : ℝ} {b : List Bool}

theorem run_pos (q : ℝ) (v : Valid A n) : Pos (run q A n).labels := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    exact step_pos (v.nn n (by omega)) (ih (v.shorten (by omega))) n q

theorem linear (q : ℝ) (v : Valid A n) :
    (run q A n).labels.length ≤ n ∧ (run q A n).trace.length = n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have g := v.shorten (Nat.le_succ n)
    obtain ⟨a,b⟩ := ih g
    have h := step_size (v.nn n (by omega)) (run_pos q g) n q
    simp only [run, List.length_cons]
    omega

theorem earlier (v : Valid A (n+1)) (h₀ : t₀ ≤ (A 0).r)
    (hx : (A n).r ≤ x) : Bound A t₀ n x :=
  ⟨h₀.trans ((v.order 0 n (by omega) (by omega)).trans hx),
   fun j hj => (v.order j n (by omega) (by omega)).trans hx⟩

theorem current (v : Valid A (n+1)) (h₀ : t₀ ≤ (A 0).r) :
    Bound A t₀ (n+1) (A n).d := by
  have g := earlier v h₀ (v.fits n (by omega))
  refine ⟨g.1,fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with h|h
  · subst j; exact v.fits n (by omega)
  exact g.2 j h

theorem recurrence (hq : 0 < q) (v : Valid A (n+1)) (hx : (A n).r ≤ x) :
    Bellman q (min x (A n).d) (A n).r (A n).w (value q x (run q A (n+1)).labels)
      (run q A n).labels (hit (cut q n (A n) (run q A n).labels) (min x (A n).d)) :=
  step_bellman hq (v.fits n (by omega)) (v.nn n (by omega))
    (run_pos q (v.shorten (Nat.le_succ n))) n hx

theorem upper (hq : 0 < q) (p : Play q A t₀ n b t z) :
    ∀ x, Valid A n → t ≤ x → z ≤ value q x (run q A n).labels := by
  induction p with
  | start => intro x _ _; simp [value,run]
  | @skip n b t z old fit ih =>
    intro x v tx
    have lo := max_le_iff.mp tx
    exact (ih _ (v.shorten (Nat.le_succ n))
      (le_min lo.1 (max_le_iff.mp fit).1)).trans (recurrence hq v lo.2).skip
  | @take n b t z old fit ih =>
    intro x v tx
    obtain ⟨ht,hr⟩ := max_le_iff.mp (le_sub_iff_add_le.mpr (le_min tx fit))
    have r : (A n).r ≤ x := by linarith [max_le_iff.mp (le_sub_iff_add_le.mpr tx) |>.2]
    exact (add_le_add_left (ih _ (v.shorten (Nat.le_succ n)) ht) _).trans
      ((recurrence hq v r).buy (le_sub_iff_add_le.mp hr))

theorem recover (hq : 0 < q) (h₀ : t₀ ≤ (A 0).r) (v : Valid A n) :
    ∀ x, Bound A t₀ n x →
      ∃ t, t ≤ x ∧ Play q A t₀ n (back q (run q A n).trace x) t
        (value q x (run q A n).labels) := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨t₀,hx.1,by simpa [run,back,value] using Play.start (q:=q) (A:=A) (t₀:=t₀)⟩
  | succ n ih =>
    intro x hx
    have r := hx.2 n (by omega)
    have law := recurrence hq v r
    have prev := ih (v.shorten (Nat.le_succ n))
    rw [run]
    simp only [back]
    split
    · rename_i yes
      obtain ⟨fit,eq⟩ := law.chose yes
      obtain ⟨t,ht,p⟩ := prev _ (earlier v h₀ (le_sub_iff_add_le.mpr fit))
      have ok := le_sub_iff_add_le.mp (max_le ht (le_sub_iff_add_le.mpr fit))
      simp only [run] at eq
      rw [eq]
      exact ⟨_,(le_min_iff.mp ok).1,Play.take p (le_min_iff.mp ok).2⟩
    · rename_i no
      have fit := le_min r (v.fits n (by omega))
      obtain ⟨t,ht,p⟩ := prev _ (earlier v h₀ fit)
      have ok := le_min_iff.mp (max_le ht fit)
      have eq := law.passed (by simpa using no)
      simp only [run] at eq
      rw [eq]
      exact ⟨_,ok.1,Play.skip p ok.2⟩

def total (q : ℝ) (A : Input) (n : ℕ) := amount (run q A n).labels Site.k

theorem exact (hq : 0 < q) (h₀ : t₀ ≤ (A 0).r) (v : Valid A (n+1)) :
    (∃ t, Play q A t₀ (n+1) (back q (run q A (n+1)).trace (A n).d) t (total q A (n+1))) ∧
    ∀ b t z, Play q A t₀ (n+1) b t z → z ≤ total q A (n+1) := by
  have e : value q (A n).d (run q A (n+1)).labels = total q A (n+1) :=
    step_total hq (A n) (run q A n).labels n
  obtain ⟨t,_,p⟩ := recover hq h₀ v _ (current v h₀)
  rw [← e]
  refine ⟨⟨_,p⟩,?_⟩
  intro b t z run'
  exact upper hq run' _ v (by cases run' <;> assumption)

end Charge
