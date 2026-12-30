import Charge.ShortStep
import Charge.Lots

/-! From short-curve operations to optimality of the actual recovered
production quantities on every horizon, including signed clock drops. -/
set_option autoImplicit false
noncomputable section
namespace Charge.Short

structure Log where
  curve : Curve
  trace : List Trace

def sweep (q H : ℝ) (A : Input) : ℕ → Log
  | 0 => ⟨⟨0,[]⟩,[]⟩
  | i+1 =>
    let a := sweep q H A i
    let z := clean (A i).r a.curve
    ⟨next q H (A i) z,⟨(A i).d,pivot q (A i) z⟩::a.trace⟩

structure Admissible (q H : ℝ) (A : Input) (n : ℕ)  : Prop extends Valid A n where
  nnH : 0 ≤ H
  short : H < q
  adj : ∀ i, i+1 < n → (A i).d ≤ (A (i+1)).r+H

variable {q H x t₀ t z : ℝ} {A : Input} {n : ℕ} {b : List Bool}

theorem prior (v : Admissible q H A (n+1)) : Admissible q H A n :=
  ⟨v.toValid.shorten (Nat.le_succ n),v.nnH,v.short,fun i h => v.adj i (by omega)⟩

theorem enter (v : Admissible q H A (n+1)) :
    let C := (sweep q H A n).curve
    Pos C.L ∧ Under ((A n).r+H) C.L := by
  induction n with
  | zero => simp [sweep,Under]
  | succ n ih =>
    have step := ih (prior v)
    have s := step_ok (C:=clean (A n).r (sweep q H A n).curve) (e:=A n) v.short
      (posA step.1 _) (underA step.2 _)
    rw [sweep]
    exact ⟨s.1,fun t ht => (s.2 t ht).trans (v.adj n (by omega))⟩

theorem ceiling (v : Admissible q H A (n+1)) :
    Under (A n).d (sweep q H A (n+1)).curve.L := by
  obtain ⟨p,h⟩ := enter v
  exact (step_ok (C:=clean (A n).r (sweep q H A n).curve) (e:=A n) v.short
    (posA p _) (underA h _)).2

def Good (H : ℝ) (A : Input) (t₀ : ℝ) : ℕ → ℝ → Prop
  | 0, x => t₀ ≤ x
  | i+1, x => boundary H (A i) ≤ x

theorem predecessor (h₀ : t₀ ≤ (A 0).r) (v : Admissible q H A (n+1)) (fit : (A n).r ≤ x) :
    Good H A t₀ n x := by
  cases n with
  | zero => exact h₀.trans fit
  | succ n =>
    exact max_le ((v.order _ _ (Nat.le_succ n) (by omega)).trans fit)
      (by linarith [v.adj n (by omega)])

theorem transition (v : Admissible q H A (n+1)) (lo : boundary H (A n) ≤ x) :
    Law q (min x (A n).d) (A n) ((sweep q H A (n+1)).curve.eval x)
      (sweep q H A n).curve
      (hit (pivot q (A n) (clean (A n).r (sweep q H A n).curve)) (min x (A n).d)) := by
  obtain ⟨p,h⟩ := enter v
  have k := law (C:=clean (A n).r (sweep q H A n).curve) v.nnH v.short (v.fits _ (by omega))
    (underA h _) (posA p _) lo
  have a := le_min (max_le_iff.mp lo).1 (v.fits n (by omega))
  refine ⟨by rw [← eval_clean a]; exact k.skip,?_,?_,?_⟩
  · intro yes
    rw [← eval_clean (le_sub_iff_add_le.mpr yes)]
    exact k.buy yes
  · intro yes
    obtain ⟨fit,eq⟩ := k.chose yes
    rw [eval_clean (le_sub_iff_add_le.mpr fit)] at eq
    exact ⟨fit,eq⟩
  · intro no
    rw [← eval_clean a]
    exact k.passed no

theorem upper (h₀ : t₀ ≤ (A 0).r) (p : Play q A t₀ n b t z) :
    ∀ x, Admissible q H A n → Good H A t₀ n x → t ≤ x →
      z ≤ (sweep q H A n).curve.eval x := by
  induction p with
  | start => intro x _ _ _; simp [Curve.eval,sweep,tail]
  | @skip n b t z old fit ih =>
    intro x v hx tx
    have k := max_le_iff.mp (le_min tx fit)
    exact (ih _ (prior v) (predecessor h₀ v k.2) k.1).trans (transition v hx).skip
  | @take n b t z old fit ih =>
    intro x v hx tx
    have k := max_le_iff.mp (le_sub_iff_add_le.mpr (le_min tx fit))
    exact (add_le_add_left (ih _ (prior v) (predecessor h₀ v k.2) k.1) _).trans
      ((transition v hx).buy (le_sub_iff_add_le.mp k.2))

theorem recover (h₀ : t₀ ≤ (A 0).r) (v : Admissible q H A n) :
    ∀ x, Good H A t₀ n x → ∃ t, t ≤ x ∧ Play q A t₀ n (back q (sweep q H A n).trace x) t
      ((sweep q H A n).curve.eval x) := by
  induction n with
  | zero =>
    intro x hx
    exact ⟨t₀,hx,by simpa [sweep,back,Curve.eval,tail] using Play.start (q:=q) (A:=A) (t₀:=t₀)⟩
  | succ n ih =>
    intro x hx
    have k := transition v (x:=x) hx
    have a := le_min (max_le_iff.mp hx).1 (v.fits n (by omega))
    have prev := ih (prior v)
    rw [sweep]
    simp only [back]
    split
    · rename_i yes
      obtain ⟨fit,eq⟩ := k.chose yes
      obtain ⟨t,ht,p⟩ := prev _ (predecessor h₀ v (le_sub_iff_add_le.mpr fit))
      have ok := le_min_iff.mp (le_sub_iff_add_le.mp (max_le ht (le_sub_iff_add_le.mpr fit)))
      simp only [sweep] at eq
      rw [eq]
      exact ⟨_,ok.1,Play.take p ok.2⟩
    · rename_i no
      have eq := k.passed (by simpa using no)
      obtain ⟨t,ht,p⟩ := prev _ (predecessor h₀ v a)
      have ok := le_min_iff.mp (max_le ht a)
      simp only [sweep] at eq
      rw [eq]
      exact ⟨_,ok.1,Play.skip p ok.2⟩

theorem optimal (h₀ : t₀ ≤ (A 0).r) (v : Admissible q H A (n+1)) :
    let Z := sweep q H A (n+1)
    (∃ t, Play q A t₀ (n+1) (back q Z.trace (A n).d) t Z.curve.v) ∧
    (∀ b t z, Play q A t₀ (n+1) b t z → z ≤ Z.curve.v) := by
  have lo := headroom v.nnH (v.fits n (by omega))
  have eq : (sweep q H A (n+1)).curve.eval (A n).d = (sweep q H A (n+1)).curve.v :=
    by simp [Curve.eval,empty (ceiling v)]
  obtain ⟨t,_,p⟩ := recover h₀ v _ lo
  rw [eq] at p
  refine ⟨⟨_,p⟩,?_⟩
  intro b t z e
  exact (upper h₀ e _ v lo (by cases e <;> assumption)).trans_eq eq

theorem lots {P : Plant} (nn : 0 ≤ H) (h : H < q)
    (bounds : ∀ i, i < n+1 → P.bound i ≤ H) (ok : P.Works q (n+1)) :
    let Z := sweep q H (P.data q) (n+1)
    let cost := P.spend (n+1)-Z.curve.v
    P.Physical q (n+1) (P.fill q (n+1) (back q Z.trace (P.net q (n+1))) 0) 0 cost ∧
    ∀ a b z, P.Physical q (n+1) a b z → cost ≤ z := by
  have v : Admissible q H (P.data q) (n+1) := by
    refine ⟨Plant.valid ok,nn,h,?_⟩
    intro i hi
    linarith [Plant.overlap (q:=q) (bounds _ hi)]
  obtain ⟨⟨_,f⟩,spec⟩ := optimal (t₀:=0) le_rfl v
  dsimp only
  have lower : ∀ a b z, P.Physical q (n+1) a b z →
      P.spend (n+1) - (sweep q H (P.data q) (n+1)).curve.v ≤ z := by
    intro a b z p
    obtain ⟨s,t,e,_⟩ := Plant.closed p
    linarith [spec _ _ _ e]
  obtain ⟨paid,p,ub⟩ := Plant.realize (nn.trans_lt h) f 0 le_rfl (P.bpos _)
    (sub_nonneg.mpr (Plant.end_ok f))
  exact ⟨(le_antisymm (lower _ _ _ p) ub).symm ▸ p,lower⟩

end Charge.Short
