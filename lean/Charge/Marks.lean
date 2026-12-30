import Charge.Mixed

/-!
Signed affine marks. A single equal-coordinate group at a mass cutoff is
replaced by two marks. Both atoms must be nonnegative before any new search.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW

structure Mark where
  y : ℝ
  a : ℝ
  b : ℝ

namespace Mark

def atom (p : Mark) := p.a*p.y+p.b
def atPoint (p : Mark) (x : ℝ) := if p.y < x then p.a*x+p.b else 0
def read (L : List Mark) (x : ℝ) := (L.map fun p => p.atPoint x).sum
def slope (L : List Mark) := (L.map Mark.a).sum
def offset (L : List Mark) := (L.map Mark.b).sum
def affine (L : List Mark) (x : ℝ) := slope L * x + offset L

/-- Running slope, not the individual coefficient, must be nonnegative. -/
def Good (l s : ℝ) : List Mark → Prop
  | [] => 0 ≤ s
  | p::L => 0 ≤ s ∧ l ≤ p.y ∧ 0 ≤ p.atom ∧ Good p.y (s+p.a) L

variable {p : Mark} {A L R : List Mark} {x y l s z : ℝ}

@[simp] theorem read_nil (x : ℝ) : read [] x = 0 := rfl
@[simp] theorem read_cons (x : ℝ) (p : Mark) (L : List Mark) :
    read (p::L) x = p.atPoint x + read L x := by simp [read]
@[simp] theorem read_append (x : ℝ) (A L : List Mark) :
    read (A++L) x = read A x + read L x := by simp [read]
@[simp] theorem slope_append (A L : List Mark) :
    slope (A++L) = slope A + slope L := by simp [slope]
@[simp] theorem slope_cons (p : Mark) (L : List Mark) :
    slope (p::L) = p.a + slope L := by simp [slope]

theorem Good.zero (h : Good l s L) (hx : x ≤ l) : read L x = 0 := by
  induction L generalizing l s with
  | nil => rfl
  | cons p L ih =>
    rw [Good] at h
    have hh := hx.trans h.2.1
    rw [read_cons,atPoint,if_neg hh.not_gt,ih h.2.2.2 hh,zero_add]

theorem Good.mono (h : Good l s L) (hx : x ≤ y) :
    s*x + read L x ≤ s*y + read L y := by
  induction L generalizing x y l s with
  | nil =>
    rw [Good] at h
    simpa using mul_le_mul_of_nonneg_left hx h
  | cons p L ih =>
    rw [Good] at h
    obtain ⟨hs,_,hp,hr⟩ := h
    rw [read_cons,read_cons,atPoint,atPoint]
    by_cases hb : p.y < x
    · rw [if_pos hb,if_pos (hb.trans_le hx)]
      linarith [ih hr hx]
    rw [if_neg hb,hr.zero (le_of_not_gt hb)]
    split
    next hn =>
      have hi := ih hr hn.le
      rw [hr.zero le_rfl] at hi
      unfold atom at hp
      linarith [mul_le_mul_of_nonneg_left (le_of_not_gt hb) hs]
    next hn =>
      rw [hr.zero (le_of_not_gt hn)]
      simpa using mul_le_mul_of_nonneg_left hx hs

theorem affine_value (h : ∀ p ∈ L, p.y < x) : read L x = affine L x := by
  induction L with
  | nil => simp [affine,slope,offset]
  | cons p L ih =>
    rw [List.forall_mem_cons] at h
    rw [read_cons,atPoint,if_pos h.1,ih h.2]
    simp only [affine,slope_cons,offset,List.map_cons,List.sum_cons]
    ring

theorem Good.takeHead (h : Good l s (A++L)) : Good l s A := by
  induction A generalizing l s with
  | nil =>
    cases L with
    | nil => exact h
    | cons p L => rw [List.nil_append,Good] at h; exact h.1
  | cons p A ih =>
    rw [List.cons_append,Good] at h
    exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem Good.afterHead (h : Good l s (A++p::R)) :
    0 ≤ s+slope A ∧ 0 ≤ p.atom ∧ Good p.y (s+slope A+p.a) R ∧ 0 ≤ p.y-l := by
  induction A generalizing l s with
  | nil =>
    rw [List.nil_append,Good] at h
    simpa [slope] using And.intro h.1
      (And.intro h.2.2.1 (And.intro h.2.2.2 (sub_nonneg.mpr h.2.1)))
  | cons z A ih =>
    rw [List.cons_append,Good] at h
    have hi := ih h.2.2.2
    rw [slope_cons,← add_assoc]
    exact ⟨hi.1,hi.2.1,hi.2.2.1,by linarith [h.2.1,hi.2.2.2]⟩

def closing (L : List Mark) (y z : ℝ) : Mark := ⟨y,-slope L,z-offset L⟩
def restart (L : List Mark) (p : Mark) (z : ℝ) : Mark :=
  ⟨p.y,slope L+p.a,offset L+p.b-z⟩

theorem close_good (h : Good l s (A++p::R)) (lo : affine A p.y+s*p.y ≤ z) :
    Good l s (A++[⟨p.y,-(s+slope A),z-offset A⟩]) := by
  induction A generalizing s l z with
  | nil =>
    rw [List.nil_append,Good] at h
    simp only [List.nil_append,Good,atom,offset,slope,List.map_nil,List.sum_nil]
    simp [affine,slope,offset] at lo
    exact ⟨h.1,h.2.1,by linarith,by linarith⟩
  | cons w A ih =>
    rw [List.cons_append,Good] at h
    have hz : affine A p.y + (s+w.a)*p.y ≤ z-w.b := by
      simp only [affine,slope_cons,offset,List.map_cons,List.sum_cons] at lo ⊢
      linarith
    rw [List.cons_append,Good,slope_cons,← add_assoc]
    refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
    have eq : z-offset (w::A) = z-w.b-offset A := by simp [offset]; ring
    rw [eq]
    exact ih h.2.2.2 hz


theorem split_good (h : Good 0 0 (A++p::R))
    (lo : affine A p.y ≤ z) (hi : z ≤ affine A p.y + p.atom) :
    Good 0 0 (A++[closing A p.y z]) ∧ Good 0 0 (restart A p z :: R) := by
  have h' := h.afterHead
  simp only [zero_add,sub_zero] at h'
  constructor
  · simpa only [closing,zero_add] using close_good h (z := z) (by simpa using lo)
  rw [Good,restart]
  refine ⟨le_rfl,h'.2.2.2,?_,by simpa using h'.2.2.1⟩
  simp only [atom,affine] at hi ⊢
  linarith

theorem split_line (x : ℝ) :
    read (A++[closing A p.y z]) x + read (restart A p z::R) x = read (A++p::R) x := by
  simp only [read_append,read_cons,read_nil,atPoint,closing,restart]
  split <;> ring

theorem split_mass (h : Good 0 0 (A++p::R))
    (ha : ∀ m ∈ A, m.y < p.y)
    (lo : affine A p.y ≤ z) (hi : z ≤ affine A p.y + p.atom) (x : ℝ) :
    read (A++[closing A p.y z]) x = min (read (A++p::R) x) z ∧
    read (restart A p z::R) x = max 0 (read (A++p::R) x-z) := by
  have hs := split_good h lo hi
  have eq := split_line (A := A) (R := R) (p := p) (z := z) x
  rcases le_or_gt x p.y with hx|hx
  · have hv := hs.1.mono hx
    have hr : read (restart A p z::R) x = 0 := by
      rw [read_cons,atPoint,restart,if_neg hx.not_gt,h.afterHead.2.2.1.zero hx,add_zero]
    have hv' : read (A++[closing A p.y z]) p.y = affine A p.y := by
      simp [atPoint,closing,affine_value ha]
    rw [hv'] at hv
    rw [hr] at eq
    have hu : read (A++p::R) x ≤ z := by linarith
    rw [hr,min_eq_left hu,max_eq_left (sub_nonpos.mpr hu)]
    exact ⟨by linarith,rfl⟩
  have hl : read (A++[closing A p.y z]) x = z := by
    rw [read_append,read_cons,read_nil,atPoint,closing,if_pos hx,
      affine_value (fun m hm => (ha m hm).trans hx),affine]
    ring
  have hv := hs.2.mono (h.afterHead.2.2.2.trans (by linarith : p.y-0 ≤ x))
  rw [hs.2.zero le_rfl] at hv
  have hu : z ≤ read (A++p::R) x := by linarith
  rw [hl,min_eq_right hu,max_eq_right (sub_nonneg.mpr hu)]
  exact ⟨rfl,by linarith⟩

def translate (d : ℝ) (p : Mark) : Mark := ⟨p.y+d,p.a,p.b-p.a*d⟩

theorem translate_atom (d : ℝ) (p : Mark) : (translate d p).atom = p.atom := by
  simp only [atom,translate]
  ring

theorem translate_read (d x : ℝ) (L : List Mark) :
    read (L.map (translate d)) x = read L (x-d) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons,read_cons,atPoint,translate,ih]
    simp only [lt_sub_iff_add_lt]
    split <;> ring

theorem split_move (h : Good 0 0 (A++p::R))
    (ha : ∀ m ∈ A, m.y < p.y)
    (lo : affine A p.y ≤ z) (hi : z ≤ affine A p.y + p.atom) (d x : ℝ) :
    read ((A++[closing A p.y z]) ++ (restart A p z::R).map (translate d)) x =
      min (read (A++p::R) x) z + max 0 (read (A++p::R) (x-d)-z) := by
  rw [read_append, translate_read, (split_mass h ha lo hi x).1,
      (split_mass h ha lo hi (x-d)).2]

end Mark
end Charge.WW
