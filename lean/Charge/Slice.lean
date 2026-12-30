import Charge.Locate

/-!
An ordered row may have a negative partial slope at a tied coordinate.
Implement two list operations: cutting after an exact amount of mass and
cutting immediately before a coordinate. The first uses the strict search
of Locate. Neither operation needs an existing pivot at the cutoff, or a
strictly positive span between successive marks. Lists may retain zero
corrections. This is a specification of the logical split, not a tree.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

/-- Right density, evaluated after every mark at x. -/
def density (L : List Mark) (x : ℝ) :=
  (L.map fun p => if p.y ≤ x then p.a else 0).sum

@[simp] theorem density_nil (x : ℝ) : density [] x = 0 := rfl
@[simp] theorem density_cons (p : Mark) (L : List Mark) (x : ℝ) :
    density (p::L) x = (if p.y ≤ x then p.a else 0) + density L x := by simp [density]

def byMass (a b z : ℝ) : List Mark → List Mark × List Mark
  | [] => ([], [])
  | p::L =>
    if z < a*p.y+b+p.atom then
      if z < a*p.y+b then
        let t := (z-b)/a
        ([⟨t,-a,z-b⟩], ⟨t,a,b-z⟩::p::L)
      else
        ([⟨p.y,-a,z-b⟩], ⟨p.y,a+p.a,b+p.b-z⟩::L)
    else
      let s := byMass (a+p.a) (b+p.b) z L
      (p::s.1, s.2)

def byKey (a t : ℝ) : List Mark → List Mark × List Mark
  | [] => ([⟨t,-a,a*t⟩], [⟨t,a,-(a*t)⟩])
  | p::L =>
    if p.y < t then
      let s := byKey (a+p.a) t L
      (p::s.1, s.2)
    else
      ([⟨t,-a,a*t⟩], ⟨t,a,-(a*t)⟩::p::L)

structure Slice (l a b z t : ℝ) (L : List Mark) (s : List Mark × List Mark) : Prop where
  forward : l ≤ t
  left : Ordered l a s.1
  right : Ordered t 0 s.2
  endKeys : ∀ p ∈ s.1, p.y ≤ t
  flat : a + slope s.1 = 0
  tail : slope s.2 = a + slope L
  paid : b + offset s.1 = z
  total : ∀ x, read s.1 x + read s.2 x = read L x
  slopes : ∀ x, density s.1 x + density s.2 x = density L x
  size : s.1.length + s.2.length ≤ L.length + 2

variable {l a b z t : ℝ} {p : Mark} {L : List Mark} {s : List Mark × List Mark}

theorem Slice.openSpan (h : l ≤ t) (ha : l < t → 0 ≤ a) (hr : Ordered t a L) :
    Slice l a b (a*t+b) t L ([⟨t,-a,a*t⟩], ⟨t,a,-(a*t)⟩::L) := by
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Ordered,atom,h] using ha
  · simp [Ordered,atom,hr]
  · simp
  · simp [slope]
  · simp
  · simp [offset,add_comm]
  · intro x
    simp only [read_cons,read_nil,atPoint]
    split <;> ring
  · intro x
    simp only [density_cons, density_nil]
    split <;> ring
  · simp
    omega

theorem Slice.hit (h : Ordered l a (p::L)) (lo : a*p.y+b ≤ z)
    (hi : z ≤ a*p.y+b+p.atom) :
    Slice l a b z p.y (p::L) ([⟨p.y,-a,z-b⟩], ⟨p.y,a+p.a,b+p.b-z⟩::L) := by
  rw [Ordered] at h
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ordered]
    exact ⟨h.1,h.2.1,by simp only [atom]; linarith,by trivial⟩
  · rw [Ordered]
    refine ⟨le_rfl,fun _ => le_rfl,?_,?_⟩
    · unfold atom at hi ⊢
      dsimp
      linarith
    · simpa using h.2.2.2
  · simp
  · simp [slope]
  · simp [add_assoc]
  · simp [offset]
  · intro x
    simp only [read_cons,read_nil,atPoint]
    split <;> ring
  · intro x
    simp only [density_cons, density_nil]
    split <;> ring
  · simp
    omega

theorem Slice.prepend (d : Slice p.y (a+p.a) (b+p.b) z t L s)
    (h : Ordered l a (p::L)) : Slice l a b z t (p::L) (p::s.1,s.2) := by
  rw [Ordered] at h
  refine ⟨h.1.trans d.forward, ?_, d.right, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ordered]
    exact ⟨h.1,h.2.1,h.2.2.1,d.left⟩
  · simpa using And.intro d.forward d.endKeys
  · simpa [add_assoc] using d.flat
  · simpa [add_assoc] using d.tail
  · simpa [offset,add_assoc] using d.paid
  · intro x
    simp only [read_cons,add_assoc,d.total]
  · intro x
    simp only [density_cons,add_assoc,d.slopes]
  · simpa [add_assoc,add_left_comm,add_comm] using Nat.succ_le_succ d.size

theorem byMass_spec (h : Ordered l a L) (hz : a*l+b ≤ z)
    (found : locate a b z L = some t) : Slice l a b z t L (byMass a b z L) := by
  induction L generalizing l a b with
  | nil => simp [locate] at found
  | cons p L ih =>
    have hh := h
    rw [Ordered] at hh
    rw [locate] at found
    rw [byMass]
    by_cases hp : z < a*p.y+b+p.atom
    · rw [if_pos hp] at found ⊢
      by_cases hc : z < a*p.y+b
      · rw [if_pos hc] at found ⊢
        have ha : 0 < a := by
          by_contra! hle
          linarith [mul_le_mul_of_nonpos_left hh.1 hle]
        have ht := Option.some.inj found
        have low : l ≤ t := by rw [←ht,le_div_iff₀ ha]; linarith
        have high : t < p.y := by rw [←ht,div_lt_iff₀ ha]; linarith
        have eq : z-b = a*t := by rw [←ht,mul_div_cancel₀ _ ha.ne']
        have ord : Ordered t a (p::L) := by
          rw [Ordered]
          exact ⟨high.le,fun _ => ha.le,hh.2.2.1,hh.2.2.2⟩
        dsimp only
        rw [ht,eq,show b-z = -(a*t) by linarith]
        convert Slice.openSpan (b:=b) low (fun _ => ha.le) ord using 1
        linarith
      rw [if_neg hc] at found ⊢
      rw [← Option.some.inj found]
      exact Slice.hit h (le_of_not_gt hc) hp.le
    rw [if_neg hp] at found ⊢
    have hb : (a+p.a)*p.y + (b+p.b) ≤ z := by
      unfold atom at hp
      linarith
    exact (ih hh.2.2.2 hb found).prepend h

theorem byKey_spec (h : Ordered l a L) (flat : a+slope L = 0) (ht : l ≤ t) :
    Slice l a b (a*t+b+read L t) t L (byKey a t L) := by
  induction L generalizing l a b with
  | nil =>
    simp [slope] at flat
    rw [read_nil,add_zero,byKey]
    exact Slice.openSpan ht (fun _ => flat.ge) (by trivial)
  | cons p L ih =>
    have hh := h
    rw [Ordered] at hh
    rw [byKey]
    by_cases hp : p.y < t
    · rw [if_pos hp,read_cons,atPoint,if_pos hp]
      rw [slope_cons,← add_assoc] at flat
      have rest := ih (b:=b+p.b) hh.2.2.2 flat hp.le
      convert rest.prepend h using 1
      ring
    rw [if_neg hp]
    have ord : Ordered t a (p::L) := by
      rw [Ordered]
      exact ⟨le_of_not_gt hp,fun h' => hh.2.1 (ht.trans_lt h'),hh.2.2.1,hh.2.2.2⟩
    rw [before ord le_rfl,add_zero]
    exact Slice.openSpan ht (fun e => hh.2.1 (e.trans_le (le_of_not_gt hp))) ord

theorem Slice.before (d : Slice 0 0 0 z t L s) {x : ℝ} (hx : x ≤ t) :
    read s.1 x = read L x ∧ read s.2 x = 0 := by
  have he := Mark.before d.right hx
  exact ⟨by simpa only [he,add_zero] using d.total x,he⟩

theorem Slice.after (d : Slice 0 0 0 z t L s) {x : ℝ} (hx : t < x) :
    read s.1 x = z ∧ read s.2 x = read L x - z := by
  have hs : slope s.1 = 0 := by simpa using d.flat
  have hc : offset s.1 = z := by simpa using d.paid
  have he : read s.1 x = z := by
    rw [affine_value (fun m hm => (d.endKeys m hm).trans_lt hx), affine,hs,hc]
    ring
  exact ⟨he, by linarith [d.total x]⟩

theorem key_read (h : Ordered 0 0 L) (flat : slope L = 0) (ht : 0 ≤ t) (x : ℝ) :
    read (byKey 0 t L).1 x = read L (min x t) ∧
    read (byKey 0 t L).2 x = read L x - read L (min x t) := by
  have d : Slice 0 0 0 (read L t) t L (byKey 0 t L) := by
    simpa only [zero_mul,add_zero,zero_add] using
      byKey_spec (b:=0) h (by simpa) ht
  rcases le_or_gt x t with hx|hx
  · rw [min_eq_left hx,sub_self]
    exact d.before hx
  rw [min_eq_right hx.le]
  exact d.after hx

theorem mass_read (h : Ordered 0 0 L) (flat : slope L = 0)
    (hz : 0 ≤ z) (he : z < inclusive 0 0 0 L) :
    ∃ t, locate 0 0 z L = some t ∧ Slice 0 0 0 z t L (byMass 0 0 z L) ∧
      ∀ x : ℝ, read (byMass 0 0 z L).1 x = min (read L x) z ∧
               read (byMass 0 0 z L).2 x = max 0 (read L x - z) := by
  obtain ⟨t,found,ht,key⟩ := cutoff h flat hz he
  have d := byMass_spec h (by simpa using hz : (0:ℝ)*0+0 ≤ z) found
  refine ⟨t, found, d, fun x => ?_⟩
  rcases le_or_gt x t with hx|hx
  · have low : read L x ≤ z := by
      rcases le_total x 0 with h0|h0
      · rwa [Mark.before h h0]
      exact (key x h0).mpr hx
    rw [min_eq_left low,max_eq_left (sub_nonpos.mpr low)]
    exact d.before hx
  have high := lt_of_not_ge (mt (key x (ht.trans hx.le)).mp hx.not_ge)
  rw [min_eq_right high.le,max_eq_right (sub_nonneg.mpr high.le)]
  exact d.after hx

theorem mass_move (h : Ordered 0 0 L) (flat : slope L = 0)
    (hz : 0 ≤ z) (he : z < inclusive 0 0 0 L) (d x : ℝ) :
    read ((byMass 0 0 z L).1 ++ (byMass 0 0 z L).2.map (translate d)) x =
      min (read L x) z + max 0 (read L (x-d)-z) := by
  obtain ⟨_,_,_,v⟩ := mass_read h flat hz he
  rw [read_append, translate_read, (v x).1, (v (x-d)).2]

end Charge.WW.Mark
