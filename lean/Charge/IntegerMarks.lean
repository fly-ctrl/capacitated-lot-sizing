import Charge.Density
import Charge.IntegralTrace

/-!
Integer data. A nonintegral key cannot support positive atomic mass.
An interpolated boundary has an integer numerator and a positive
denominator no larger than the available density. No reduction to lowest
terms is needed. The main order encoding lemma is separate below.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW
namespace Stream
theorem Integral.neg {x : ℝ} (h : Integral x) : Integral (-x) := by
  simpa using int_zero.sub h
theorem Integral.mul {x y : ℝ} (h : Integral x) (e : Integral y) : Integral (x*y) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := e
  exact ⟨a*b,by push_cast; rfl⟩
end Stream

namespace Mark
open _root_.Charge.WW.Stream

/-- A witness for the stored, possibly unreduced denominator. -/
def Denom (S y : ℝ) := ∃ n d : ℤ, 0 < (d:ℝ) ∧ (d:ℝ) ≤ S ∧ y * (d:ℝ) = (n:ℝ)

structure IntegerMark (S : ℝ) (p : Mark) : Prop where
  slope : Integral p.a
  bias : Integral p.b
  product : Integral (p.a*p.y)
  support : p.atom ≠ 0 → Integral p.y
  den : Denom S p.y

def Exact (S : ℝ) (L : List Mark) := ∀ p ∈ L, IntegerMark S p

variable {l a b t z S : ℝ} {A B L : List Mark} {p : Mark}

theorem int_key (hs : 1 ≤ S) (i : Integral t) : Denom S t := by
  obtain ⟨n,rfl⟩ := i
  exact ⟨n,1,by simp,by simpa,by simp⟩

theorem mark_at_integer (hs : 1 ≤ S) (ia : Integral a) (ib : Integral b) (it : Integral t) :
    IntegerMark S ⟨t,a,b⟩ := ⟨ia,ib,ia.mul it,fun _ => it,int_key hs it⟩

theorem mark_on_line (ia : Integral a) (ib : Integral b) (h : a*t+b = 0)
    (ht : Denom S t) : IntegerMark S ⟨t,a,b⟩ := by
  refine ⟨ia,ib,?_,?_,ht⟩
  · change Integral (a*t)
    rw [show a*t = -b by linarith]
    exact ib.neg
  · exact fun ne => (ne h).elim

theorem Exact.sum (h : Exact S L) :
    Integral (slope L) ∧ Integral (offset L) := by
  induction L with
  | nil => exact ⟨int_zero,int_zero⟩
  | cons p L ih =>
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp h
    obtain ⟨is,io⟩ := ih w
    rw [slope_cons]
    exact ⟨v.slope.add is,by simpa [offset] using v.bias.add io⟩

theorem Exact.merge (ha : Exact S A) (hb : Exact S B) : Exact S (meld A B) := by
  intro p hp
  have e := List.merge_perm_append (xs:=A) (ys:=B) leMark
  rcases List.mem_append.mp (e.mem_iff.mp hp) with r | r
  · exact ha p r
  · exact hb p r

theorem Exact.key (h : Exact S L) (hs : 1 ≤ S) (ia : Integral a) (it : Integral t) :
    Exact S (byKey a t L).1 ∧ Exact S (byKey a t L).2 := by
  have e := mark_at_integer hs ia.neg (ia.mul it) it
  have f := mark_at_integer hs ia (ia.mul it).neg it
  induction L generalizing a with
  | nil => simpa [Exact,byKey] using And.intro e f
  | cons p L ih =>
    rw [byKey]
    split
    · obtain ⟨v,w⟩ := List.forall_mem_cons.mp h
      have ix := ia.add v.slope
      obtain ⟨r,s⟩ := ih w ix (mark_at_integer hs ix.neg (ix.mul it) it)
                               (mark_at_integer hs ix (ix.mul it).neg it)
      exact ⟨List.forall_mem_cons.mpr ⟨v,r⟩,s⟩
    · exact ⟨by simpa [Exact] using e,List.forall_mem_cons.mpr ⟨f,h⟩⟩

theorem Exact.mass (h : Exact S L) (hs : 1 ≤ S) (ord : Ordered l a L)
    (ia : Integral a) (ib : Integral b) (iz : Integral z) (hz : a*l+b ≤ z)
    (bound : ∀ x, l ≤ x → a+density L x ≤ S) :
    Exact S (byMass a b z L).1 ∧ Exact S (byMass a b z L).2 := by
  induction L generalizing l a b with
  | nil => simp [Exact,byMass]
  | cons p L ih =>
    have all := h
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp h
    rw [Ordered] at ord
    rw [byMass]
    by_cases hp : z < a*p.y+b+p.atom
    · rw [if_pos hp]
      by_cases hc : z < a*p.y+b
      · rw [if_pos hc]
        have ha : 0 < a := by
          by_contra! neg
          linarith [mul_le_mul_of_nonpos_left ord.1 neg]
        have step : l < p.y := by
          by_contra! le
          linarith [mul_le_mul_of_nonneg_left le ha.le]
        have maxa : a ≤ S := by
          have u := bound l le_rfl
          rwa [density_cons,if_neg step.not_ge,ord.2.2.2.below step,zero_add,add_zero] at u
        let y := (z-b)/a
        have e : a*y = z-b := mul_div_cancel₀ _ ha.ne'
        have d : Denom S y := by
          obtain ⟨m,hm⟩ := ia
          obtain ⟨n,hn⟩ := iz.sub ib
          exact ⟨n,m,by rwa [←hm],by rwa [←hm],by rw [←hm,mul_comm,e,hn]⟩
        have r := mark_on_line ia.neg (iz.sub ib) (by linarith) d
        have s := mark_on_line ia (ib.sub iz) (by linarith) d
        exact ⟨by simpa [Exact] using r, List.forall_mem_cons.mpr ⟨s,all⟩⟩
      rw [if_neg hc]
      have iy := v.support (by linarith)
      have r := mark_at_integer hs ia.neg (iz.sub ib) iy
      have s := mark_at_integer hs (ia.add v.slope) ((ib.add v.bias).sub iz) iy
      exact ⟨by simpa [Exact] using r, List.forall_mem_cons.mpr ⟨s,w⟩⟩
    rw [if_neg hp]
    have lo : (a+p.a)*p.y+(b+p.b) ≤ z := by unfold atom at hp; linarith
    have upper : ∀ x, p.y ≤ x → a+p.a+density L x ≤ S := by
      intro x hx
      have u := bound x (ord.1.trans hx)
      rwa [density_cons,if_pos hx,←add_assoc] at u
    obtain ⟨r,s⟩ := ih w ord.2.2.2 (ia.add v.slope) (ib.add v.bias) lo upper
    exact ⟨List.forall_mem_cons.mpr ⟨v,r⟩,s⟩

theorem Exact.split (h : Exact S L) {C : List (List Mark)} (led : Ledger S (L::C))
    (hs : 1 ≤ S) (iz : Integral z) (hz : 0 ≤ z) :
    Exact S (byMass 0 0 z L).1 ∧ Exact S (byMass 0 0 z L).2 :=
  h.mass hs led.head.1 int_zero int_zero iz (by simpa) fun x _ => by simpa using led.individual x

end Mark
end Charge.WW
