import Charge.Row
import Charge.Mixed

/-!
A finite-list realization of threshold queries and fee updates.
The logical endpoint bounds the cumulative, even if zero contributions
are stored farther to the right.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

structure Supports (Z : ℝ) (L : List Mark) : Prop where
  valid : ValidRow L
  nn : 0 ≤ Z
  flat : ∀ x, Z ≤ x → read L x = read L Z

variable {l a Z f q x D : ℝ} {L : List Mark}

theorem pastLast (h : Ordered l a L) :
    l ≤ last l L ∧ ∀ p ∈ L, p.y ≤ last l L := by
  induction L generalizing l a with
  | nil => simp [last]
  | cons p L ih =>
    rw [Ordered] at h
    have r := ih h.2.2.2
    exact ⟨h.1.trans r.1, List.forall_mem_cons.mpr ⟨r.1,r.2⟩⟩

theorem Supports.endValue (h : Supports Z L) :
    inclusive 0 0 0 L = read L Z := by
  let u := max (last 0 L) Z + 1
  have hi : ∀ p ∈ L, p.y < u := fun p hp =>
    ((pastLast h.valid.1).2 p hp).trans_lt (by unfold u; linarith [le_max_left (last 0 L) Z])
  have hu : Z ≤ u := by unfold u; linarith [le_max_right (last 0 L) Z]
  rw [← h.flat u hu,affine_value hi]
  simp [inclusive,affine,h.valid.2]

theorem Supports.budget (h : Supports Z L) (hf : 0 ≤ f) (x : ℝ) :
    read L x ≤ f ↔ x ≤ (locate 0 0 f L).getD Z ∨ read L Z ≤ f := by
  rcases le_or_gt (read L Z) f with he|he
  · have ht := (none_iff h.valid.1 (show (0:ℝ)*0+0 ≤ f by simpa)).mpr
      (h.endValue.trans_le he)
    have hy : read L x ≤ f := by
      rcases le_total x 0 with hx|hx
      · rw [before h.valid.1 hx]
        exact hf
      have hi := locate_spec h.valid.1 (by simp [h.valid.2])
        (show (0:ℝ)*0+0 ≤ f by simpa) hx
      simpa [ht,allows] using hi
    simp [he,hy]
  obtain ⟨t,ht,hn,hr⟩ := cutoff h.valid.1 h.valid.2 hf (he.trans_eq h.endValue.symm)
  rcases le_total 0 x with hx|hx
  · simpa [ht,he.not_ge] using hr x hx
  simp [ht,he.not_ge,before h.valid.1 hx,hf,hx.trans hn]

def feeCut (Z f : ℝ) (L : List Mark) := (locate 0 0 f L).getD Z

theorem Supports.feeCut_eq (h : Supports Z L) (hf : 0 ≤ f) (c : ℝ) :
    feeCut Z f L = (Frame.mk Z c (read L)).readCut f := by
  symm
  apply IsGreatest.csSup_eq
  change IsGreatest {x | x ≤ Z ∧ read L x ≤ f} (feeCut Z f L)
  rcases le_or_gt (read L Z) f with he|he
  · have ht := (none_iff h.valid.1 (show (0:ℝ)*0+0 ≤ f by simpa)).mpr
      (h.endValue.trans_le he)
    simp only [feeCut,ht,Option.getD_none]
    exact ⟨⟨le_rfl,he⟩,fun _ hx => hx.1⟩
  have lt : feeCut Z f L < Z := by
    by_contra! hle
    exact he.not_ge ((h.budget hf Z).mpr (Or.inl hle))
  refine ⟨⟨lt.le,(h.budget hf _).mpr (Or.inl le_rfl)⟩,?_⟩
  intro x hx
  exact ((h.budget hf x).mp hx.2).resolve_right he.not_ge

def feeUpdate (Z q f : ℝ) (m : ℕ) (L : List Mark) :=
  if f < inclusive 0 0 0 L then
    (byMass 0 0 f L).1 ++ (byMass 0 0 f L).2.map (translate (m*q))
  else meld L [⟨Z,0,f - read L Z⟩]

theorem Supports.fee_ok (h : Supports Z L) (hq : 0 < q) (hf : 0 ≤ f) (m : ℕ) :
    ValidRow (feeUpdate Z q f m L) ∧
    (feeUpdate Z q f m L).length ≤ L.length + 2 ∧
    read (feeUpdate Z q f m L) = offer q Z f m (read L) := by
  unfold feeUpdate
  split
  next he =>
    have a := mass_rows h.valid hf he (mul_nonneg (Nat.cast_nonneg m) hq.le)
    refine ⟨a.1,a.2.1,?_⟩
    funext x
    rw [a.2.2 x,offer]
    split
    · rfl
    next hx =>
      rw [h.flat x (le_of_not_ge hx), min_eq_right (he.trans_eq h.endValue).le]
  next he =>
    have hi : read L Z ≤ f := h.endValue.symm.trans_le (le_of_not_gt he)
    have hu (x : ℝ) : read L x ≤ f := (h.budget hf x).mpr (Or.inr hi)
    let M : List Mark := [⟨Z,0,f-read L Z⟩]
    have v : ValidRow M := by
      simp [M,ValidRow,Ordered,atom,h.nn,hi,slope]
    refine ⟨h.valid.meld v,?_,?_⟩
    · rw [(meld_values (A:=L) (B:=M) 0).2.2]
      simp [M]
    funext x
    rw [(meld_values (A:=L) (B:=M) x).1,offer,max_eq_left (sub_nonpos.mpr (hu _)),add_zero]
    rcases le_or_gt x Z with hx|hx
    · simp [M,atPoint,hx,hx.not_gt,min_eq_left (hu x)]
    simp [M,atPoint,hx,hx.not_ge,h.flat x hx.le]

end Charge.WW.Mark
