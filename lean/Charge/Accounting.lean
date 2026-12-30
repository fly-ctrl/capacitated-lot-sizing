import Charge.Cover

/-! Scalar recurrence and permanence of retirement. -/
set_option autoImplicit false
noncomputable section
namespace Charge

def debit (q d : ℝ) (p : Site) : ℝ := loss q d p.y

theorem raise_scalar {L : Bag} {a : Deal} {i : ℕ} {r v : ℝ}
    (p : Proper i r v L a) (q : ℝ) :
    amount (raised q i a) Site.k = amount L Site.k + v := by
  rw [raised,amt_append,amt_act,p.account _ (by rfl)]
  change amount a.up (fun x => Site.k x + (1 : ℝ)) + _ = _
  rw [amt_add,← p.exact_mass,mass]
  ring

theorem clip_scalar {q : ℝ} (hq : 0 < q) (d : ℝ) (i : ℕ) (L : Bag) :
    amount (act (clip q d i) L) Site.k = amount L Site.k - amount L (debit q d) := by
  rw [eq_sub_iff_add_eq,amt_act,← amt_add]
  apply amt_congr
  intro t _
  simp only [clip,debit]
  split
  · rename_i le
    simp [(loss_zero hq _ _).mpr le]
  · simp

theorem running_total {q : ℝ} {A : Input} {i : ℕ} (hq : 0 < q) (v : Valid A (i+1)) :
    let L := (run q A i).labels
    let a := allocate i (A i).r (A i).w L
    total q A (i+1) =
      total q A i + (A i).w - amount (raised q i a) (debit q (A i).d) := by
  have h := allocate_spec i (A i).r (v.nn i (by omega))
    (run_pos q (v.shorten (Nat.le_succ i)))
  simp only [total,run,step,clip_scalar hq,raise_scalar h]

def dead (r : ℝ) (L : Bag) := L.filter (fun t => decide (t.p.y ≤ r))
def active (r : ℝ) (L : Bag) := L.filter (fun t => !decide (t.p.y ≤ r))

theorem partition (r : ℝ) (L : Bag) : (dead r L ++ active r L).Perm L :=
  List.filter_append_perm (fun t : Token => decide (t.p.y ≤ r)) L

theorem retired_value {q x r : ℝ} (hq : 0 < q) (hr : r ≤ x) (L : Bag) :
    value q x L = amount (dead r L) Site.k + value q x (active r L) := by
  unfold value
  rw [← amt_perm (partition r L) (pay q x),amt_append]
  congr 1
  apply amt_congr
  intro t ht
  have le : t.p.y ≤ r := of_decide_eq_true (List.mem_filter.mp ht).2
  simp [pay,(loss_zero hq _ _).mpr (le.trans hr)]

/-- Permanently retaining a dead token's terminal record has exactly
the same effect as setting it aside before the current operation. -/
theorem arbitrary_order {i : ℕ} {r v : ℝ} {L : Bag} (hv : 0 ≤ v) (h : Pos L) :
    let u := allocate i r v (active r L)
    Proper i r v L ⟨u.up, u.stay ++ dead r L⟩ := by
  have hp : Pos (active r L) := fun t ht => h _ (List.mem_filter.mp ht).1
  have hd : Pos (dead r L) := fun t ht => h _ (List.mem_filter.mp ht).1
  have a := allocate_spec i r hv hp
  have perm := partition r L
  dsimp only
  refine ⟨⟨a.positive.1,(pos_append ..).mpr ⟨a.positive.2,hd⟩⟩,a.exact_mass,?_,
    a.start,?_,?_,?_,?_⟩
  · intro f hf
    have e := amt_perm perm f
    rw [amt_append,a.account f hf] at e
    rw [amt_append]
    linarith
  · intro s hs t ht
    rcases List.mem_append.mp hs with u|u
    · exact a.between s u t ht
    exact le_trans (of_decide_eq_true (List.mem_filter.mp u).2) (a.start t ht)
  · intro t ht
    rcases a.fromUp t ht with e|⟨s,hs,e⟩
    · exact Or.inl e
    exact Or.inr ⟨s,(List.mem_filter.mp hs).1,e⟩
  · intro t ht
    rcases List.mem_append.mp ht with u|u
    · obtain ⟨s,hs,e⟩ := a.fromStay t u
      exact ⟨s,(List.mem_filter.mp hs).1,e⟩
    exact ⟨t,(List.mem_filter.mp u).1,rfl⟩
  · have hl := perm.length_eq
    have hs := a.size
    simp only [List.length_append] at hl ⊢
    omega

theorem dead_fixed {r d : ℝ} (h : r ≤ d) (q : ℝ) (i : ℕ) (L : Bag) :
    act (clip q d i) (dead r L) = dead r L := by
  unfold act
  apply List.map_congr_left (g:=id) (l:=dead r L) ?_ |>.trans (List.map_id _)
  intro t ht
  have le : t.p.y ≤ r := of_decide_eq_true (List.mem_filter.mp ht).2
  simp [clip,le.trans h]

end Charge
