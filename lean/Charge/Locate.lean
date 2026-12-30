import Charge.Marks

/-!
Strict inclusive-prefix search with ties and interpolation.
Intermediate slopes within an equal-coordinate group may be negative.
Only slopes on intervals of positive length are constrained.
-/
set_option autoImplicit false
noncomputable section

namespace Charge.WW.Mark

def Ordered (l a : ℝ) : List Mark → Prop
  | [] => True
  | p::L => l ≤ p.y ∧ (l < p.y → 0 ≤ a) ∧ 0 ≤ p.atom ∧ Ordered p.y (a+p.a) L

def last (l : ℝ) : List Mark → ℝ
  | [] => l
  | p::L => last p.y L

def inclusive (l a b : ℝ) (L : List Mark) :=
  (a+slope L)*last l L + (b+offset L)

def locate (a b z : ℝ) : List Mark → Option ℝ
  | [] => none
  | p::L =>
    if z < a*p.y+b+p.atom then
      if z < a*p.y+b then some ((z-b)/a) else some p.y
    else locate (a+p.a) (b+p.b) z L

def allows (o : Option ℝ) (x : ℝ) : Prop :=
  match o with
  | none => True
  | some t => x ≤ t

variable {a b z l x : ℝ} {p : Mark} {A L R : List Mark}

theorem allows.back {o : Option ℝ} {y : ℝ} (h : allows o y) (hx : x ≤ y) :
    allows o x := by
  cases o with
  | none => trivial
  | some t => exact hx.trans h

theorem before (h : Ordered l a L) (hx : x ≤ l) : read L x = 0 := by
  induction L generalizing l a with
  | nil => rfl
  | cons p L ih =>
    rw [Ordered] at h
    have hh := hx.trans h.1
    rw [read_cons,atPoint,if_neg hh.not_gt,ih h.2.2.2 hh,zero_add]

theorem span (h : Ordered l a (p::L)) (hx : l ≤ x) (hy : x ≤ p.y) :
    a*l ≤ a*x ∧ a*x ≤ a*p.y := by
  rw [Ordered] at h
  rcases h.1.eq_or_lt with he|he
  · rw [le_antisymm hy (he ▸ hx),he]
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨mul_le_mul_of_nonneg_left hx (h.2.1 he),
    mul_le_mul_of_nonneg_left hy (h.2.1 he)⟩

theorem lower (h : Ordered l a L) (flat : a+slope L = 0) (hx : l ≤ x) :
    a*l ≤ a*x + read L x := by
  induction L generalizing l a with
  | nil =>
    simp [slope] at flat
    simp [flat]
  | cons p L ih =>
    have hh := h
    rw [Ordered] at hh
    rw [read_cons,atPoint]
    split
    next hy =>
      rw [slope_cons,← add_assoc] at flat
      have left := (span h hh.1 le_rfl).1
      have right := ih hh.2.2.2 flat hy.le
      have value := hh.2.2.1
      unfold atom at value
      linarith
    next hy =>
      have le := le_of_not_gt hy
      rw [before hh.2.2.2 le]
      linarith [(span h hx le).1]

theorem inclusive_cons (l a b : ℝ) (p : Mark) (L : List Mark) :
    inclusive l a b (p::L) = inclusive p.y (a+p.a) (b+p.b) L := by
  simp only [inclusive,slope_cons,offset,List.map_cons,List.sum_cons,last]
  ring

theorem inc_lower (h : Ordered l a L) (b : ℝ) :
    a*l+b ≤ inclusive l a b L := by
  induction L generalizing a b l with
  | nil => simp [inclusive,slope,last,offset]
  | cons p L ih =>
    have hh := h
    rw [Ordered] at hh
    rw [inclusive_cons]
    have ha := hh.2.2.1
    unfold atom at ha
    linarith [(span h hh.1 le_rfl).1,ih hh.2.2.2 (b+p.b)]

theorem none_iff (h : Ordered l a L) (hz : a*l+b ≤ z) :
    locate a b z L = none ↔ inclusive l a b L ≤ z := by
  induction L generalizing l a b with
  | nil => simpa [locate,inclusive,slope,offset,last] using hz
  | cons p L ih =>
    rw [Ordered] at h
    rw [locate,inclusive_cons]
    have hv : a*p.y+b+p.atom = (a+p.a)*p.y+(b+p.b) := by unfold atom; ring
    split
    next gt =>
      have hl := inc_lower h.2.2.2 (b+p.b)
      have hn : ¬ inclusive p.y (a+p.a) (b+p.b) L ≤ z := by linarith
      simp only [hn]
      split <;> simp
    next le =>
      exact ih h.2.2.2 (by linarith)


/-- Tree descent can test a whole left subtree by its last key and
    aggregate coefficients. No positivity assumption on an intercept. -/
theorem branch (h : Ordered l a A) (hz : a*l+b ≤ z) (R : List Mark) :
    locate a b z (A++R) =
      if z < inclusive l a b A then locate a b z A
      else locate (a+slope A) (b+offset A) z R := by
  induction A generalizing l a b with
  | nil =>
    have hn : ¬ z < inclusive l a b [] := by
      simp only [inclusive,last,slope,offset,List.map_nil,List.sum_nil,add_zero]
      exact hz.not_gt
    simp [hn,slope,offset]
  | cons p A ih =>
    rw [Ordered] at h
    rw [List.cons_append,locate,locate,inclusive_cons]
    have hv : a*p.y+b+p.atom = (a+p.a)*p.y+(b+p.b) := by unfold atom; ring
    by_cases hp : z < a*p.y+b+p.atom
    · have lt : z < inclusive p.y (a+p.a) (b+p.b) A :=
        lt_of_lt_of_le (by linarith) (inc_lower h.2.2.2 (b+p.b))
      rw [if_pos hp,if_pos lt,if_pos hp]
    rw [if_neg hp,if_neg hp,ih h.2.2.2 (by linarith),slope_cons]
    simp only [offset,List.map_cons,List.sum_cons,add_assoc]

/-- Every test quantity is classified exactly by the recorded cutoff. -/
theorem locate_spec (h : Ordered l a L) (flat : a+slope L = 0) (hz : a*l+b ≤ z)
    (hx : l ≤ x) :
    a*x+b+read L x ≤ z ↔ allows (locate a b z L) x := by
  induction L generalizing l a b x with
  | nil =>
    simp [slope] at flat
    simp [flat] at hz
    simp [locate,allows,flat,hz]
  | cons p L ih =>
    have hh := h
    rw [Ordered] at hh
    rw [slope_cons,← add_assoc] at flat
    have hv : a*p.y+b+p.atom = (a+p.a)*p.y+(b+p.b) := by unfold atom; ring
    have pre : x ≤ p.y → read (p::L) x = 0 := by
      intro hle
      rw [read_cons,atPoint,if_neg hle.not_gt,before hh.2.2.2 hle,zero_add]
    have post : p.y < x → a*x+b+read (p::L) x =
        (a+p.a)*x+(b+p.b)+read L x := by
      intro hgt
      rw [read_cons,atPoint,if_pos hgt]
      ring
    rw [locate]
    by_cases hp : z < a*p.y+b+p.atom
    · rw [if_pos hp]
      by_cases hc : z < a*p.y+b
      · have ha : 0 < a := by
          by_contra! hle
          linarith [mul_le_mul_of_nonpos_left hh.1 hle]
        rw [if_pos hc,allows,le_div_iff₀ ha]
        rcases le_or_gt x p.y with hy|hy
        · rw [pre hy]
          constructor <;> intro <;> linarith
        rw [post hy]
        have hi := lower hh.2.2.2 flat hy.le
        have hx' := mul_lt_mul_of_pos_right hy ha
        constructor <;> intro <;> linarith
      rw [if_neg hc,allows]
      rcases le_or_gt x p.y with hy|hy
      · rw [pre hy]
        exact iff_of_true (by linarith [(span h hx hy).2]) hy
      rw [post hy]
      exact iff_of_false (by linarith [lower hh.2.2.2 flat hy.le]) hy.not_ge
    rw [if_neg hp]
    have hz' : (a+p.a)*p.y+(b+p.b) ≤ z := by linarith
    rcases le_or_gt x p.y with hy|hy
    · rw [pre hy]
      have atKey := (ih hh.2.2.2 flat hz' le_rfl).mp
        (by rw [before hh.2.2.2 le_rfl,add_zero]; exact hz')
      exact iff_of_true (by linarith [hh.2.2.1,(span h hx hy).2]) (atKey.back hy)
    rw [post hy]
    exact ih hh.2.2.2 flat hz' hy.le

theorem cutoff (h : Ordered 0 0 L) (flat : slope L = 0)
    (hz : 0 ≤ z) (he : z < inclusive 0 0 0 L) :
    ∃ t, locate 0 0 z L = some t ∧ 0 ≤ t ∧
        ∀ x : ℝ, 0 ≤ x → (read L x ≤ z ↔ x ≤ t) := by
  have nn : locate 0 0 z L ≠ none := fun hn =>
    he.not_ge ((none_iff h (by simpa using hz : (0:ℝ)*0+0 ≤ z)).mp hn)
  obtain ⟨t,ht⟩ := Option.ne_none_iff_exists'.mp nn
  have key : ∀ x : ℝ, 0 ≤ x → (read L x ≤ z ↔ x ≤ t) := by
    intro x hx
    simpa [ht,allows] using locate_spec h (by simpa) (by simpa using hz : (0:ℝ)*0+0 ≤ z) hx
  exact ⟨t,ht,(key 0 le_rfl).mp (by rwa [before h le_rfl]),key⟩

end Charge.WW.Mark
