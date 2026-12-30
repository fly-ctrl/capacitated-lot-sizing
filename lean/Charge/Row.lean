import Charge.Slice

/-!
Closure of ordered affine dictionaries, including sorted merging with
ties. No nonnegative slope is required inside a tied group. Each argument
of a merge is a complete row. Fragments produced by either split become
complete rows after the two boundary corrections.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

variable {l a b t z d : ℝ} {A B L : List Mark} {p : Mark}

def ValidRow (L : List Mark) := Ordered 0 0 L ∧ slope L = 0

def leMark (p q : Mark) := decide (p.y ≤ q.y)
def meld (A B : List Mark) := A.merge B leMark

theorem meld_values (x : ℝ) :
    read (meld A B) x = read A x + read B x ∧
    slope (meld A B) = slope A + slope B ∧
    (meld A B).length = A.length + B.length := by
  have perm := List.merge_perm_append (xs:=A) (ys:=B) leMark
  rw [← read_append, ← slope_append]
  exact ⟨(perm.map fun p : Mark => p.atPoint x).sum_eq,
         (perm.map Mark.a).sum_eq, List.length_merge ..⟩

theorem Ordered.shiftBase (h : Ordered l a (p::L)) (hl : l ≤ t) (ht : t ≤ p.y) :
    Ordered t a (p::L) := by
  rw [Ordered] at h ⊢
  exact ⟨ht,fun e => h.2.1 (hl.trans_lt e),h.2.2⟩

theorem Ordered.merge (ha : Ordered l a A) (hb : Ordered l b B)
    (ea : a+slope A = 0) (eb : b+slope B = 0) :
    Ordered l (a+b) (meld A B) := by
  induction A generalizing B l a b with
  | nil =>
    simp [slope] at ea
    simpa [meld,ea] using hb
  | cons p A ih =>
    induction B generalizing l b with
    | nil =>
      simp [slope] at eb
      simpa [meld,eb] using ha
    | cons q B inner =>
      have hp := ha
      have hq := hb
      rw [Ordered] at hp hq
      unfold meld
      rw [List.merge]
      simp only [leMark,decide_eq_true_eq]
      split
      next h =>
        rw [Ordered]
        refine ⟨hp.1,fun e => add_nonneg (hp.2.1 e) (hq.2.1 (e.trans_le h)),hp.2.2.1,?_⟩
        rw [slope_cons,← add_assoc] at ea
        rw [add_right_comm a b p.a]
        exact ih hp.2.2.2 (hb.shiftBase hp.1 h) ea eb
      next h =>
        rw [Ordered]
        have h' := (lt_of_not_ge h).le
        refine ⟨hq.1,fun e => add_nonneg (hp.2.1 (e.trans_le h')) (hq.2.1 e),hq.2.2.1,?_⟩
        rw [slope_cons,← add_assoc] at eb
        rw [add_assoc]
        exact inner (ha.shiftBase hq.1 h') hq.2.2.2 eb

theorem ValidRow.meld (ha : ValidRow A) (hb : ValidRow B) : ValidRow (Mark.meld A B) := by
  refine ⟨?_,?_⟩
  · simpa only [zero_add] using ha.1.merge hb.1 (by simp [ha.2]) (by simp [hb.2])
  · simp [(meld_values (A:=A) (B:=B) 0).2.1, ha.2,hb.2]

theorem Ordered.startZero (h : Ordered t 0 L) (ht : l ≤ t) : Ordered l 0 L := by
  cases L with
  | nil => trivial
  | cons p L =>
    rw [Ordered] at h ⊢
    exact ⟨ht.trans h.1,fun _ => le_rfl,h.2.2⟩

theorem Ordered.translate (h : Ordered l a L) (d : ℝ) :
    Ordered (l+d) a (L.map (Mark.translate d)) := by
  induction L generalizing l a with
  | nil => trivial
  | cons p L ih =>
    rw [Ordered] at h
    rw [List.map_cons, Ordered, translate_atom]
    simp only [Mark.translate, add_le_add_iff_right, add_lt_add_iff_right]
    exact ⟨h.1,h.2.1,h.2.2.1,ih h.2.2.2⟩

theorem slope_shift (d : ℝ) (L : List Mark) : slope (L.map (translate d)) = slope L := by
  induction L with
  | nil => rfl
  | cons p L ih => simp only [List.map_cons,slope_cons,ih,translate]

theorem Ordered.paste (ha : Ordered l a A) (flat : a+slope A = 0)
    (ht : l ≤ t) (h : ∀ p ∈ A, p.y ≤ t) (hb : Ordered t 0 B) :
    Ordered l a (A++B) := by
  induction A generalizing l a with
  | nil =>
    simp [slope] at flat
    subst a
    exact hb.startZero ht
  | cons p A ih =>
    rw [Ordered] at ha
    rw [List.cons_append,Ordered]
    rw [slope_cons,← add_assoc] at flat
    simp only [List.forall_mem_cons] at h
    exact ⟨ha.1,ha.2.1,ha.2.2.1,ih ha.2.2.2 flat h.1 h.2⟩

variable {s : List Mark × List Mark}

theorem Slice.rows (v : ValidRow L) (h : Slice 0 0 0 z t L s) :
    ValidRow s.1 ∧ ValidRow s.2 := by
  exact ⟨⟨h.left,by simpa using h.flat⟩,
         ⟨h.right.startZero h.forward,by simpa [v.2] using h.tail⟩⟩

theorem Slice.lifted (v : ValidRow L) (h : Slice 0 0 0 z t L s) (hd : 0 ≤ d) :
    ValidRow (s.1 ++ s.2.map (translate d)) ∧
    (s.1 ++ s.2.map (translate d)).length ≤ L.length + 2 := by
  have w := h.rows v
  have f : t ≤ t+d := le_add_of_nonneg_right hd
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact h.left.paste h.flat h.forward h.endKeys ((h.right.translate d).startZero f)
  · rw [slope_append,slope_shift,w.1.2,w.2.2,zero_add]
  · simpa using h.size

theorem key_rows (v : ValidRow L) (ht : 0 ≤ t) :
    ValidRow (byKey 0 t L).1 ∧ ValidRow (byKey 0 t L).2 ∧
    (byKey 0 t L).1.length + (byKey 0 t L).2.length ≤ L.length + 2 := by
  have h := byKey_spec (b:=0) v.1 (by simp [v.2]) ht
  exact ⟨(h.rows v).1,(h.rows v).2,h.size⟩

theorem mass_rows (v : ValidRow L) (hz : 0 ≤ z) (he : z < inclusive 0 0 0 L) (hd : 0 ≤ d) :
    let out := (byMass 0 0 z L).1 ++ (byMass 0 0 z L).2.map (translate d)
    ValidRow out ∧ out.length ≤ L.length + 2 ∧
    ∀ x, read out x = min (read L x) z + max 0 (read L (x-d)-z) := by
  obtain ⟨_,_,h,_⟩ := mass_read v.1 v.2 hz he
  have hi := h.lifted v hd
  exact ⟨hi.1,hi.2,mass_move v.1 v.2 hz he d⟩

end Charge.WW.Mark
