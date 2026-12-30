import Charge.Weights

/-! The minimum translated position is a complete traceback record. -/
set_option autoImplicit false
noncomputable section
namespace Charge

def threshold (q : ℝ) : Bag → Option ℝ
  | [] => none
  | t::ts => some (match threshold q ts with
      | none => t.p.y+q
      | some y => min (t.p.y+q) y)

def hit (p : Option ℝ) (x : ℝ) : Bool :=
  match p with
  | none => false
  | some y => decide (y ≤ x)

theorem threshold_spec (q x : ℝ) (L : Bag) :
    hit (threshold q L) x = true ↔ ∃ t ∈ L, t.p.y+q ≤ x := by
  induction L with
  | nil => simp [hit,threshold]
  | cons t ts ih =>
    have e : (∃ u ∈ t::ts, u.p.y+q ≤ x) ↔ t.p.y+q ≤ x ∨ ∃ u ∈ ts, u.p.y+q ≤ x := by
      simp [or_and_right,exists_or]
    rw [e,← ih,threshold]
    cases threshold q ts <;> simp [hit]

def value (q x : ℝ) (L : Bag) := amount L (pay q x)
def raised (q : ℝ) (i : ℕ) (a : Deal) : Bag := act (lift q i) a.up ++ a.stay
def step (q : ℝ) (i : ℕ) (e : Row) (L : Bag) : Bag :=
  act (clip q e.d i) (raised q i (allocate i e.r e.w L))
def cut (q : ℝ) (i : ℕ) (e : Row) (L : Bag) :=
  threshold q (allocate i e.r e.w L).up

structure Bellman (q x r w v : ℝ) (L : Bag) (take : Bool) : Prop where
  skip : value q x L ≤ v
  buy : r+q ≤ x → value q (x-q) L + w ≤ v
  chose : take = true → r+q ≤ x ∧ v = value q (x-q) L + w
  passed : take = false → v = value q x L

variable {q x r v : ℝ} {i : ℕ} {a : Deal} {L : Bag}

theorem lifted_amount (hq : 0 < q) (prop : Proper i r v L a) (x : ℝ) :
    value q x (raised q i a) =
      amount a.up (pay q (x-q)) + v + amount a.stay (pay q x) := by
  unfold value raised
  rw [amt_append,amt_act]
  have h : amount a.up (fun p => pay q x (lift q i p)) =
      amount a.up (fun p => pay q (x-q) p + 1) :=
    amt_congr (fun t _ => pay_lift hq x i t.p)
  rw [h,amt_add]
  exact congrArg (fun y => amount a.up (pay q (x-q)) + y + amount a.stay (pay q x))
    prop.exact_mass

theorem promoted (hq : 0 < q) (prop : Proper i r v L a) (hx : r ≤ x) :
    Bellman q x r v (value q x (raised q i a)) L (hit (threshold q a.up) x) := by
  have account (z : ℝ) (hz : r ≤ z) :
      value q z L = amount a.up (pay q z) + amount a.stay (pay q z) :=
    prop.account _ (pay_seed hq hz i)
  constructor
  · rw [account x hx]
    simp only [value,raised,amt_append,amt_act]
    exact add_le_add_left (amt_le prop.positive.1 (fun t _ => pay_lift_ge hq x i t.p)) _
  · intro fit
    rw [lifted_amount hq prop,account _ (by linarith)]
    have he : amount a.stay (pay q (x-q)) ≤ amount a.stay (pay q x) :=
      amt_le prop.positive.2 (fun t _ => pay_mono hq (by linarith) t.p)
    linarith
  · intro yes
    obtain ⟨t,ht,h⟩ := (threshold_spec ..).mp yes
    have fit := prop.start t ht
    refine ⟨by linarith,?_⟩
    rw [lifted_amount hq prop,account _ (by linarith)]
    have he : amount a.stay (pay q x) = amount a.stay (pay q (x-q)) := by
      apply amt_congr
      intro s hs
      exact pay_early hq (by linarith [prop.between s hs t ht])
    rw [he]; ring
  · intro no
    rw [account x hx]
    simp only [value,raised,amt_append,amt_act]
    have he : amount a.up (fun p => pay q x (lift q i p)) = amount a.up (pay q x) := by
      apply amt_congr
      intro t ht
      apply pay_late hq
      exact lt_of_not_ge fun h => Bool.noConfusion
        (no.symm.trans ((threshold_spec ..).mpr ⟨t,ht,h⟩))
    rw [he]

theorem clipped (hq : 0 < q) (x d : ℝ) (i : ℕ) (L : Bag) :
    value q x (act (clip q d i) L) = value q (min x d) L := by
  unfold value
  rw [amt_act]
  exact amt_congr (fun t _ => pay_clip hq d x i t.p)

theorem step_bellman (hq : 0 < q) {e : Row} (h : e.r ≤ e.d) (hv : 0 ≤ e.w) (p : Pos L)
    (i : ℕ) (hx : e.r ≤ x) :
    Bellman q (min x e.d) e.r e.w (value q x (step q i e L)) L
      (hit (cut q i e L) (min x e.d)) := by
  rw [step,clipped hq]
  exact promoted hq (allocate_spec i _ hv p) (le_min hx h)

theorem step_pos {e : Row} (hv : 0 ≤ e.w) (p : Pos L) (i : ℕ) (q : ℝ) :
    Pos (step q i e L) := by
  obtain ⟨a,b⟩ := (allocate_spec i e.r hv p).positive
  exact Pos.act ((pos_append ..).mpr ⟨a.act _,b⟩) _

theorem step_size {e : Row} (hv : 0 ≤ e.w) (p : Pos L) (i : ℕ) (q : ℝ) :
    (step q i e L).length ≤ L.length + 1 := by
  simpa only [step,act,raised,List.length_map,List.length_append] using
    (allocate_spec i e.r hv p).size

theorem step_total (hq : 0 < q) (e : Row) (L : Bag) (i : ℕ) :
    value q e.d (step q i e L) = amount (step q i e L) Site.k := by
  apply amt_congr
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  simp only [pay,(loss_zero hq _ _).mpr (clip_le hq _ _ _),Nat.cast_zero,sub_zero]

end Charge
