import Charge.FiniteOffer

/-!
In a single real-coordinate row, equal keys can be combined after
every lift. Only the two boundaries D and D+q can acquire new keys.
The argument bounds lengths of list states, not runtime or allocations.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

variable {l a q D : ℝ} {p u : Mark} {L : List Mark}

def cohead (p : Mark) : List Mark → List Mark
  | [] => [p]
  | u::L => if p.y = u.y then ⟨p.y,p.a+u.a,p.b+u.b⟩::L else p::u::L

def combine : List Mark → List Mark
  | [] => []
  | p::L => cohead p (combine L)

theorem head_value (x : ℝ) (p : Mark) (L : List Mark) :
    slope (cohead p L) = p.a + slope L ∧
    read (cohead p L) x = p.atPoint x + read L x := by
  cases L with
  | nil => simp [cohead]
  | cons u L =>
    rw [cohead]
    split
    next h =>
      simp only [slope_cons,read_cons,atPoint,h,add_assoc]
      refine ⟨trivial,?_⟩
      split <;> ring
    simp

theorem combine_value (x : ℝ) (L : List Mark) :
    slope (combine L) = slope L ∧ read (combine L) x = read L x := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons p L ih =>
    rw [combine,(head_value x p _).1,(head_value x p _).2,ih.1,ih.2]
    exact ⟨(slope_cons ..).symm,(read_cons ..).symm⟩

theorem all_keys_ge (h : Ordered l a L) : ∀ u ∈ L, l ≤ u.y := by
  induction L generalizing l a with
  | nil => simp
  | cons p L ih =>
    rw [Ordered] at h
    exact List.forall_mem_cons.mpr ⟨h.1,fun u hu => h.1.trans (ih h.2.2.2 u hu)⟩

theorem combine_order (h : Ordered l a L) :
    Ordered l a (combine L) ∧ ((combine L).map Mark.y).Nodup := by
  induction L generalizing l a with
  | nil => exact ⟨trivial,List.nodup_nil⟩
  | cons p L ih =>
    rw [Ordered] at h
    rw [combine]
    have r := ih h.2.2.2
    cases eq : combine L with
    | nil =>
      rw [cohead]
      exact ⟨⟨h.1,h.2.1,h.2.2.1,trivial⟩,by simp⟩
    | cons u U =>
      rw [eq] at r
      rw [cohead]
      have e := r.1
      rw [Ordered] at e
      split
      next hy =>
        refine ⟨?_,by simpa only [List.map_cons,hy] using r.2⟩
        rw [Ordered]
        refine ⟨h.1,h.2.1,?_,?_⟩
        · simp only [atom,hy,add_mul]
          have s := h.2.2.1
          have t := e.2.2.1
          simp only [atom,hy] at s t
          linarith
        simpa only [add_assoc,hy] using e.2.2.2
      next hy =>
        refine ⟨⟨h.1,h.2.1,h.2.2.1,r.1⟩,?_⟩
        rw [List.map_cons,List.nodup_cons]
        refine ⟨?_,r.2⟩
        intro hh
        obtain ⟨v,hv,hyv⟩ := List.mem_map.mp hh
        have lt := lt_of_le_of_ne e.1 hy
        rw [List.mem_cons] at hv
        rcases hv with rfl|hv
        · exact hy hyv.symm
        linarith [all_keys_ge e.2.2.2 v hv]

theorem ValidRow.combine (h : ValidRow L) : ValidRow (Mark.combine L) :=
  ⟨(combine_order h.1).1, (combine_value 0 L).1.trans h.2⟩

def weigh (w : ℝ → ℕ) (L : List Mark) := (L.map fun p => w p.y).sum

@[simp] theorem weigh_nil (w : ℝ → ℕ) : weigh w [] = 0 := rfl
@[simp] theorem weigh_cons (w : ℝ → ℕ) (p : Mark) (L : List Mark) :
    weigh w (p::L) = w p.y + weigh w L := by simp [weigh]

theorem weigh_meld (w : ℝ → ℕ) (A B : List Mark) :
    weigh w (meld A B) = weigh w A + weigh w B := by
  have r := List.merge_perm_append (xs:=A) (ys:=B) leMark
  simpa [weigh,meld] using (r.map (fun p : Mark => w p.y)).sum_eq

theorem weigh_combine (w : ℝ → ℕ) (L : List Mark) :
    weigh w (combine L) ≤ weigh w L := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    rw [combine,weigh_cons]
    cases eq : combine L with
    | nil => simp [cohead]
    | cons u U =>
      rw [eq,weigh_cons] at ih
      rw [cohead]
      split <;> simp only [weigh_cons] <;> omega

def keep (q D y : ℝ) : ℕ := if y = D ∨ y = D+q then 0 else 1

theorem weigh_le (q D : ℝ) (L : List Mark) : weigh (keep q D) L ≤ L.length := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    have h : keep q D p.y ≤ 1 := by unfold keep; split <;> decide
    rw [weigh_cons,List.length_cons]
    omega

theorem length_le (q D : ℝ) (h : (L.map Mark.y).Nodup) :
    L.length ≤ weigh (keep q D) L + 2 := by
  have hy (T : List Mark) : T.length ≤ weigh (keep q D) T +
      (T.map Mark.y).count D + (T.map Mark.y).count (D+q) := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rw [weigh_cons,List.length_cons,List.map_cons,List.count_cons,List.count_cons]
      simp only [keep, beq_iff_eq]
      split_ifs <;> grind
  have cnt (z : ℝ) (R : List ℝ) (u : R.Nodup) : R.count z ≤ 1 := by
    induction R with
    | nil => simp
    | cons x R ih =>
      rw [List.nodup_cons] at u
      rw [List.count_cons]
      by_cases e : x = z
      · subst z
        simp [List.count_eq_zero_of_not_mem u.1]
      simpa [e] using ih u.2
  have l := cnt D _ h
  have r := cnt (D+q) _ h
  have := hy L
  omega

theorem weigh_lift (hq : 0 < q) (a : ℝ) (L : List Mark) :
    weigh (keep q D) ((byKey a D L).1.map (translate q)) +
    weigh (keep q D) (byKey a D L).2 ≤ weigh (keep q D) L := by
  induction L generalizing a with
  | nil => simp [byKey,translate,keep]
  | cons p L ih =>
    rw [byKey]
    split
    next h =>
      have e : keep q D p.y = 1 := by
        simp [keep,ne_of_lt h,ne_of_lt (by linarith : p.y < D+q)]
      have le : keep q D (translate q p).y ≤ 1 := by unfold keep; split <;> decide
      simp only [List.map_cons,weigh_cons,e]
      have := ih (a+p.a)
      omega
    simp [translate,keep]

end Charge.WW.Mark
