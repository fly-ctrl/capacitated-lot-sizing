import Charge.Row

/-!
The sum of right densities in a residue column. Full-row translations
leave the argument unchanged. Row labels, tree costs and address bounds
are deliberately absent. Each elementary ledger operation is local.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

variable {l x a z t S : ℝ} {A B L : List Mark} {p : Mark}
variable {C D : List (List Mark)} {w : List Mark × List Mark}

theorem Ordered.below (h : Ordered l a L) (hx : x < l) : density L x = 0 := by
  induction L generalizing l a with
  | nil => rfl
  | cons p L ih =>
    rw [Ordered] at h
    have lt := hx.trans_le h.1
    rw [density_cons, if_neg lt.not_ge, ih h.2.2.2 lt,zero_add]

theorem Ordered.nonneg (h : Ordered l a L) (flat : a+slope L = 0) (hx : l ≤ x) :
    0 ≤ a+density L x := by
  induction L generalizing l a with
  | nil =>
    simp [slope] at flat
    simp [flat]
  | cons p L ih =>
    rw [Ordered] at h
    rw [density_cons]
    by_cases hp : p.y ≤ x
    · rw [if_pos hp,← add_assoc]
      rw [slope_cons,← add_assoc] at flat
      exact ih h.2.2.2 flat hp
    rw [if_neg hp,h.2.2.2.below (lt_of_not_ge hp),zero_add,add_zero]
    exact h.2.1 (hx.trans_lt (lt_of_not_ge hp))

theorem ValidRow.nonneg (h : ValidRow L) (x : ℝ) : 0 ≤ density L x := by
  rcases lt_or_ge x 0 with hx|hx
  · exact (h.1.below hx).ge
  simpa only [zero_add] using h.1.nonneg (by simp [h.2]) hx

theorem meld_density (x : ℝ) : density (meld A B) x = density A x + density B x := by
  have perm := List.merge_perm_append (xs:=A) (ys:=B) leMark
  have eq := (perm.map fun p : Mark => if p.y ≤ x then p.a else 0).sum_eq
  simpa [density,meld] using eq

def column (C : List (List Mark)) (x : ℝ) := (C.map fun L => density L x).sum

@[simp] theorem column_cons (x : ℝ) : column (L::C) x = density L x + column C x := by
  simp [column]

structure Ledger (S : ℝ) (C : List (List Mark)) : Prop where
  ok : ∀ L ∈ C, ValidRow L
  bound : ∀ x, column C x ≤ S

namespace Ledger

theorem empty : Ledger 0 [] := ⟨by simp,by simp [column]⟩

theorem reorder (h : Ledger S C) (e : C.Perm D) : Ledger S D := by
  refine ⟨fun L hm => h.ok L (e.mem_iff.mpr hm),fun x => ?_⟩
  have eq : column C x = column D x := (e.map fun L => density L x).sum_eq
  exact eq ▸ h.bound x

theorem head (h : Ledger S (A::C)) : ValidRow A := h.ok A (by simp)

theorem nonneg (h : Ledger S C) (x : ℝ) : 0 ≤ column C x := by
  unfold column
  apply List.sum_nonneg
  intro v hv
  obtain ⟨L,hm,rfl⟩ := List.mem_map.mp hv
  exact (h.ok L hm).nonneg x

theorem discard (h : Ledger S (A::C)) : Ledger S C := by
  refine ⟨fun L hm => h.ok L (List.mem_cons_of_mem _ hm),fun x => ?_⟩
  have e := h.bound x
  rw [column_cons] at e
  linarith [h.head.nonneg x]

theorem individual (h : Ledger S (A::C)) (x : ℝ) : density A x ≤ S := by
  have e := h.bound x
  rw [column_cons] at e
  linarith [h.discard.nonneg x]

theorem combine (h : Ledger S (A::B::C)) : Ledger S (meld A B::C) := by
  constructor
  · simpa only [List.forall_mem_cons] using
      And.intro (h.head.meld h.discard.head) h.discard.discard.ok
  · intro x
    simpa only [column_cons,meld_density,add_assoc] using h.bound x

theorem separate (h : Ledger S (L::C)) (d : Slice 0 0 0 z t L w) :
    Ledger S (w.1::w.2::C) := by
  have v := d.rows h.head
  constructor
  · simpa only [List.forall_mem_cons] using And.intro v.1 (And.intro v.2 h.discard.ok)
  · intro x
    rw [column_cons,column_cons,← add_assoc,d.slopes]
    exact (column_cons x).symm.trans_le (h.bound x)

theorem inject (h : Ledger S C) (v : Ledger a D) : Ledger (S+a) (D++C) := by
  constructor
  · intro L hl
    rcases List.mem_append.mp hl with e|e
    · exact v.ok _ e
    · exact h.ok _ e
  · intro x
    have e : column (D++C) x = column D x + column C x := by simp [column]
    rw [e,add_comm S]
    exact add_le_add (v.bound x) (h.bound x)

theorem insert_atom (h : Ledger S C) (hy : 0 ≤ t) (hz : 0 ≤ z) :
    Ledger S ([⟨t,0,z⟩]::C) := by
  have v : ValidRow [⟨t,0,z⟩] := by simp [ValidRow,Ordered,atom,slope,hy,hz]
  refine ⟨by simpa using And.intro v h.ok, fun x => ?_⟩
  simpa [column_cons] using h.bound x

def band (l t a : ℝ) : List Mark := [⟨l,a,-(a*l)⟩,⟨t,-a,a*t⟩]

theorem band_ok (hl : 0 ≤ l) (ht : l ≤ t) (ha : 0 ≤ a) : ValidRow (band l t a) := by
  simp [ValidRow,band,Ordered,atom,slope,hl,ht,ha]

theorem band_density (hl : l ≤ t) (x : ℝ) :
    density (band l t a) x = if l ≤ x ∧ x < t then a else 0 := by
  by_cases hx : l ≤ x
  · by_cases ht : t ≤ x
    · simp [band,hx,ht,ht.not_gt]
    · simp [band,hx,ht,lt_of_not_ge ht]
  simp [band,hx,show ¬ t ≤ x from fun e => hx (hl.trans e)]

theorem one_band (hl : 0 ≤ l) (ht : l ≤ t) (ha : 0 ≤ a) : Ledger a [band l t a] := by
  refine ⟨by simpa using band_ok hl ht ha, fun x => ?_⟩
  rw [column_cons,band_density ht]
  have hz : column [] x = 0 := rfl
  rw [hz,add_zero]
  split <;> first | exact le_rfl | exact ha

theorem wrap_band {q : ℝ} (ht : 0 ≤ t) (htl : t ≤ l) (hl : l ≤ q) (ha : 0 ≤ a) :
    Ledger a [band l q a, band 0 t a] := by
  constructor
  · simpa using And.intro (band_ok (ht.trans htl) hl ha) (band_ok le_rfl ht ha)
  · intro x
    rw [column_cons,column_cons,band_density hl,band_density ht]
    have hz : column [] x = 0 := rfl
    rw [hz,add_zero]
    split
    next hx =>
      rw [if_neg (fun e => (htl.trans hx.1).not_gt e.2),add_zero]
    rw [zero_add]
    split <;> first | exact le_rfl | exact ha

end Ledger
end Charge.WW.Mark
