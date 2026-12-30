import Charge.Accounting

/-! An independent representation on a short overlap. It uses genuine
jumps instead of periodic credits, and never melds interleaved lists. -/
set_option autoImplicit false
noncomputable section
namespace Charge.Short

def beyond (x : ℝ) (p : Site) : ℝ := if x < p.y then 1 else 0
def tail (x : ℝ) (L : Bag) := amount L (beyond x)
def Under (d : ℝ) (L : Bag) := ∀ t ∈ L, t.p.y ≤ d

structure Curve where
  v : ℝ
  L : Bag

def Curve.eval (C : Curve) (x : ℝ) := C.v - tail x C.L
def clean (r : ℝ) (C : Curve) : Curve := ⟨C.v,active r C.L⟩
def low (q : ℝ) (e : Row) (C : Curve) := dead (e.d-q) C.L
def gain (q : ℝ) (e : Row) (C : Curve) := max 0 (e.w-tail (e.d-q) C.L)
def piece (q : ℝ) (e : Row) (C : Curve) :=
  allocate 0 e.r (gain q e C) (low q e C)

def advance (q : ℝ) (e : Row) (C : Curve) : Curve :=
  if e.r+q ≤ e.d then
    ⟨C.v + gain q e C,active (e.d-q) C.L ++ act (lift q 0) (piece q e C).up⟩
  else ⟨C.eval e.d,dead e.d C.L⟩

def boundary (H : ℝ) (e : Row) := max e.r (e.d-H)
def next (q H : ℝ) (e : Row) (C : Curve) := clean (boundary H e) (advance q e C)
def pivot (q : ℝ) (e : Row) (C : Curve) :=
  if e.r+q ≤ e.d then threshold q (piece q e C).up else none

variable {q H x d r g : ℝ} {C : Curve} {e : Row} {L : Bag} {a : Deal}

theorem posA (p : Pos L) (r : ℝ) : Pos (active r L) :=
  fun _ ht => p _ (List.mem_filter.mp ht).1

theorem posD (p : Pos L) (r : ℝ) : Pos (dead r L) :=
  fun _ ht => p _ (List.mem_filter.mp ht).1

theorem underD (r : ℝ) (L : Bag) : Under r (dead r L) :=
  fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2

theorem underA (h : Under d L) (r : ℝ) : Under d (active r L) :=
  fun _ ht => h _ (List.mem_filter.mp ht).1

theorem nn (p : Pos L) (x : ℝ) : 0 ≤ tail x L := by
  apply amt_pos p
  intro t ht
  simp only [beyond]; split <;> simp

theorem empty (h : Under x L) : tail x L = 0 := by
  have he : amount L (beyond x) = amount L (fun _ => 0) := by
    apply amt_congr
    intro t ht
    simp [beyond,not_lt.mpr (h _ ht)]
  rw [tail,he]
  induction L <;> simp_all [amount,Under]

theorem full (h : ∀ t ∈ L, x < t.p.y) : tail x L = mass L := by
  apply amt_congr
  intro t ht
  simp [beyond,h _ ht]

theorem mass_positive (p : Pos L) {t : Token} (ht : t ∈ L) : 0 < mass L := by
  cases L with
  | nil => contradiction
  | cons a l =>
    have h : 0 ≤ mass l :=
      amt_pos ((pos_cons ..).mp p).2 (by intros; norm_num)
    simp only [mass,amt_cons,mul_one] at *
    exact add_pos_of_pos_of_nonneg (p _ List.mem_cons_self) h

theorem tail_sep (d x : ℝ) (L : Bag) :
    tail x L = tail x (dead d L) + tail x (active d L) := by
  rw [tail,← amt_perm (partition d L),amt_append]; rfl

theorem tail_active (h : d ≤ x) (L : Bag) : tail x (active d L) = tail x L := by
  rw [tail_sep d x L, empty (show Under x (dead d L) from
    fun t ht => (underD d L t ht).trans h), zero_add]

theorem tail_dead (h : x ≤ d) (L : Bag) :
    tail x L = tail x (dead d L) + tail d L := by
  have f (z : ℝ) (hz : z ≤ d) : tail z (active d L) = mass (active d L) := by
    apply full
    intro t ht
    have h₁ : d < t.p.y := by simpa using (List.mem_filter.mp ht).2
    exact hz.trans_lt h₁
  exact (tail_sep d x L).trans (by rw [f x h,← f d le_rfl, tail_active le_rfl])

theorem eval_clean (h : r ≤ x) (C : Curve) : (clean r C).eval x = C.eval x := by
  simp only [clean,Curve.eval,tail_active h]

theorem lift_tail (q x : ℝ) (L : Bag) :
    tail x (act (lift q 0) L) = tail (x-q) L := by
  unfold tail
  rw [amt_act]
  apply amt_congr
  intro t ht
  by_cases h : x < t.p.y + q
  · simp [beyond,lift,h,sub_lt_iff_lt_add.mpr h]
  · simp [beyond,lift,h,mt sub_lt_iff_lt_add.mp h]

theorem piece_ok (p : Pos C.L) (e : Row) (q : ℝ) :
    Proper 0 e.r (gain q e C) (low q e C) (piece q e C) :=
  allocate_spec _ _ (le_max_left ..) (posD p _)

theorem headroom (hq : 0 ≤ H) (h : e.r ≤ e.d) : boundary H e ≤ e.d :=
  max_le h (sub_le_self _ hq)

theorem step_ok (h : H < q) (p : Pos C.L) (u : Under (e.r+H) C.L) :
    Pos (next q H e C).L ∧ Under e.d (next q H e C).L := by
  have prop := piece_ok p e q
  unfold next clean advance
  split
  · rename_i yes
    refine ⟨posA ((pos_append ..).mpr ⟨posA p _,prop.positive.1.act _⟩) _, underA ?_ _⟩
    intro t ht
    rcases List.mem_append.mp ht with ht|ht
    · have := underA u (e.d-q) t ht
      linarith
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
    change s.p.y+q ≤ e.d
    rcases prop.fromUp s hs with e₁|⟨v,hv,eq⟩
    · rw [e₁]; exact yes
    rw [eq]; linarith [underD (e.d-q) C.L v hv]
  exact ⟨posA (posD p _) _,underA (underD _ _) _⟩

theorem shortened (p : Pos C.L) (lo : e.r+q ≤ x) (hi : x ≤ e.d) :
    tail (x-q) C.L = tail (x-q) (piece q e C).up +
      tail (x-q) (piece q e C).stay + tail (e.d-q) C.L := by
  have prop := piece_ok p e q
  rw [tail_dead (show x-q ≤ e.d-q by linarith) C.L]
  have he := prop.account (beyond (x-q)) (by
    simp [beyond,seed,not_lt.mpr (le_sub_iff_add_le.mpr lo)])
  exact congrArg (· + tail (e.d-q) C.L) he

theorem tall (h : H < q) (u : Under (e.r+H) C.L) (lo : e.r+q ≤ x) :
    C.eval x = C.v := by
  simp only [Curve.eval,empty (show Under x C.L from
    fun t ht => (u _ ht).trans (by linarith)), sub_zero]

theorem eval_good (h : e.r+q ≤ e.d) (lo : e.d-q ≤ x) :
    (advance q e C).eval x =
      C.eval x + gain q e C - tail (x-q) (piece q e C).up := by
  simp only [advance,if_pos h,Curve.eval]
  have t (M N : Bag) : tail x (M++N) = tail x M + tail x N := amt_append M N _
  rw [t,tail_active lo,lift_tail]; ring

structure Law (q x : ℝ) (e : Row) (v : ℝ) (C : Curve) (take : Bool) : Prop where
  skip : C.eval x ≤ v
  buy : e.r+q ≤ x → C.eval (x-q) + e.w ≤ v
  chose : take = true → e.r+q ≤ x ∧ v = C.eval (x-q) + e.w
  passed : take = false → v = C.eval x

theorem active_law (h : H < q) (u : Under (e.r+H) C.L) (p : Pos C.L)
    (fit : e.r+q ≤ e.d) (lo : e.d-q ≤ x) (hi : x ≤ e.d) :
    Law q x e ((advance q e C).eval x) C (hit (pivot q e C) x) := by
  have prop := piece_ok p e q
  have k := eval_good (C:=C) fit lo
  have eq := prop.exact_mass
  have take : hit (pivot q e C) x = true ↔ ∃ t ∈ (piece q e C).up, t.p.y+q ≤ x := by
    rw [pivot,if_pos fit,threshold_spec]
  constructor
  · have le : tail (x-q) (piece q e C).up ≤ mass (piece q e C).up := by
      apply amt_le prop.positive.1
      intro t ht; simp only [beyond]; split <;> simp
    linarith
  · intro yes
    have w : e.w - tail (e.d-q) C.L ≤ gain q e C := le_max_right ..
    rw [k,tall h u yes,Curve.eval,shortened p yes hi]
    linarith [nn prop.positive.2 (x-q)]
  · intro yes
    obtain ⟨t,ht,good⟩ := take.mp yes
    have pos : 0 < gain q e C := eq ▸ mass_positive prop.positive.1 ht
    have w : gain q e C = e.w-tail (e.d-q) C.L := by
      unfold gain at pos ⊢
      exact max_eq_right (by rcases max_choice 0 (e.w-tail (e.d-q) C.L) with a|a <;> linarith)
    have yes' : e.r+q ≤ x := by linarith [prop.start _ ht]
    have stay : Under (x-q) (piece q e C).stay :=
      fun s hs => by linarith [prop.between s hs t ht]
    refine ⟨yes',?_⟩
    rw [k,tall h u yes',Curve.eval,shortened p yes' hi,empty stay,w]
    ring
  · intro no
    have all : ∀ t ∈ (piece q e C).up, x-q < t.p.y := by
      intro t ht
      by_contra! bad
      exact Bool.noConfusion (no.symm.trans (take.mpr ⟨t,ht,by linarith⟩))
    rw [k,full all,eq]; ring

theorem law (hq : 0 ≤ H) (h : H < q) (f : e.r ≤ e.d)
    (u : Under (e.r+H) C.L) (p : Pos C.L) (lo : boundary H e ≤ x) :
    Law q (min x e.d) e ((next q H e C).eval x) C (hit (pivot q e C) (min x e.d)) := by
  have lo' := le_min lo (headroom hq f)
  have use : (next q H e C).eval x = (advance q e C).eval (min x e.d) := by
    rw [← eval_clean lo' (advance q e C)]
    rcases le_total x e.d with h₁|h₁
    · rw [min_eq_left h₁]; rfl
    rw [min_eq_right h₁]
    have upper := (step_ok h p u).2
    have upper' : Under x (next q H e C).L := fun t ht => (upper _ ht).trans h₁
    change (next q H e C).eval x = (next q H e C).eval e.d
    rw [Curve.eval,Curve.eval,empty upper,empty upper']
  rw [use]
  by_cases fit : e.r+q ≤ e.d
  · exact active_law h u p fit (by linarith [(max_le_iff.mp lo').2]) (min_le_right ..)
  have val : (advance q e C).eval (min x e.d) = C.eval (min x e.d) := by
    simp only [advance,if_neg fit,Curve.eval]
    linarith [tail_dead (min_le_right x e.d) C.L]
  rw [val]
  exact ⟨le_rfl,fun yes => (fit (yes.trans (min_le_right ..))).elim,
    by simp [pivot,fit,hit],fun _ => rfl⟩

end Charge.Short
