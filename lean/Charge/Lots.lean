import Charge.Cover

/-!
Fixed throughput, setup costs only. A physical production is divisible
in [0,q]. It exactly balances demand and inventory. There is no disposal
operation. A true clock bit denotes a *closed* slot.
-/
set_option autoImplicit false
noncomputable section
namespace Charge

structure Plant where
  bound : ℕ → ℝ
  demand : ℕ → ℝ
  fee : ℕ → ℝ
  bpos : ∀ i, 0 ≤ bound i
  dpos : ∀ i, 0 ≤ demand i
  fpos : ∀ i, 0 ≤ fee i

namespace Plant
def net (P : Plant) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => P.net q i + q - P.demand i

def spend (P : Plant) : ℕ → ℝ
  | 0 => 0
  | i+1 => P.spend i + P.fee i

def rel (P : Plant) (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => max (P.rel q i) (P.net q (i+1) - P.bound (i+1))

def data (P : Plant) (q : ℝ) (i : ℕ) : Row :=
  ⟨P.rel q i,P.net q (i+1),P.fee i⟩

inductive Physical (P : Plant) (q : ℝ) : ℕ → List ℝ → ℝ → ℝ → Prop
 | start : Physical P q 0 [] 0 0
 | supply {n prod b z u after} (old : Physical P q n prod b z)
     (prodLo : 0 ≤ u) (prodHi : u ≤ q)
     (nonneg : 0 ≤ after) (cap : after ≤ P.bound (n+1))
     (balance : b+u = P.demand n+after) :
     Physical P q (n+1) (u::prod) after (z + if 0 < u then P.fee n else 0)

/-- The same backward calculation used in lots.py. -/
def fill (P : Plant) (q : ℝ) : ℕ → List Bool → ℝ → List ℝ
  | n+1, bit::bits, b =>
      let a := max 0 (P.demand n + b - if bit then 0 else q)
      (P.demand n+b-a)::P.fill q n bits a
  | _, _, _ => []

variable {P : Plant} {q b z t : ℝ} {n : ℕ} {bits : List Bool} {prod : List ℝ}

theorem mono (P : Plant) (q : ℝ) : Monotone (P.rel q) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_max_left ..

theorem cap_end (P : Plant) (q : ℝ) (n : ℕ) :
    P.net q n - P.bound n ≤ P.rel q n := by
  cases n with
  | zero => simpa [net,rel] using P.bpos 0
  | succ n => exact le_max_right ..

theorem end_ok (p : Play q (P.data q) 0 n bits t z) : t ≤ P.net q n := by
  cases p with
  | start => exact le_rfl
  | skip _ fit | take _ fit => exact fit

theorem realize (h : 0 < q) (p : Play q (P.data q) 0 n bits t z) :
    ∀ b, 0 ≤ b → b ≤ P.bound n → b ≤ P.net q n-t →
    ∃ paid, Physical P q n (P.fill q n bits b) b paid ∧ paid ≤ P.spend n-z := by
  induction p with
  | start =>
    intro b lo _ hi
    simp [net] at hi
    have : b = 0 := le_antisymm hi lo
    subst b
    exact ⟨0, .start, by simp [spend]⟩
  | @skip n a t z old fit ih =>
    intro b lo cap hi
    change b ≤ P.net q (n+1) - max t (P.rel q n) at hi
    change max t (P.rel q n) ≤ P.net q (n+1) at fit
    rw [net] at hi fit
    let x := max 0 (P.demand n+b-q)
    have h₁ : x ≤ P.net q n-t := by
      exact max_le (sub_nonneg.mpr (end_ok old)) (by linarith [le_max_left t (P.rel q n)])
    have h₂ : x ≤ P.bound n := by
      apply max_le (P.bpos n)
      linarith [P.cap_end q n,le_max_right t (P.rel q n)]
    obtain ⟨paid,hp,bill⟩ := ih x (le_max_left ..) h₂ h₁
    have xlo : 0 ≤ P.demand n+b-x :=
      sub_nonneg.mpr (max_le (add_nonneg (P.dpos n) lo) (by linarith))
    have xhi : P.demand n+b-x ≤ q := by linarith [show P.demand n+b-q ≤ x from le_max_right ..]
    simp only [fill,Bool.false_eq_true,↓reduceIte]
    refine ⟨_, Physical.supply hp xlo xhi lo cap (by ring), ?_⟩
    rw [spend]
    split <;> linarith [P.fpos n]
  | @take n a t z old fit ih =>
    intro b lo cap hi
    change b ≤ P.net q (n+1) - (max t (P.rel q n)+q) at hi
    rw [net] at hi
    have d := add_nonneg (P.dpos n) lo
    have h₁ : P.demand n+b ≤ P.net q n-t := by linarith [le_max_left t (P.rel q n)]
    have h₂ : P.demand n+b ≤ P.bound n := by
      linarith [P.cap_end q n,le_max_right t (P.rel q n)]
    obtain ⟨paid,hp,bill⟩ := ih _ d h₂ h₁
    simp only [fill,↓reduceIte,sub_zero,max_eq_right d,sub_self]
    refine ⟨_, Physical.supply hp le_rfl h.le lo cap (by ring), ?_⟩
    simp only [data,spend,lt_self_iff_false,↓reduceIte]
    linarith

theorem closed (p : Physical P q n prod b z) :
    ∃ a t, Play q (P.data q) 0 n a t (P.spend n-z) ∧ b ≤ P.net q n-t ∧
      P.rel q n ≤ P.net q n-b ∧ 0 ≤ b := by
  induction p with
  | start => exact ⟨[], 0, by simpa [spend] using (Play.start (q:=q) (A:=P.data q) (t₀:=0)),
      by simp [net], by simp [rel,net],le_rfl⟩
  | @supply n old b z u after hp lo hi nonneg cap balance ih =>
    obtain ⟨a,t,oldPlay,ht,hrel,hb⟩ := ih
    have prep : max t (P.rel q n) ≤ P.net q n-b := max_le (by linarith) hrel
    have relnext : P.rel q (n+1) ≤ P.net q (n+1)-after := by
      rw [rel,net]
      exact max_le (by linarith) (by linarith)
    rw [spend]
    split
    · have next : max t (P.rel q n) ≤ P.net q (n+1)-after := by rw [net]; linarith
      rw [show P.spend n+P.fee n-(z+P.fee n)=P.spend n-z by ring]
      exact ⟨_,_,Play.skip oldPlay (next.trans (sub_le_self _ nonneg)),
        by simp only [data]; linarith, relnext,nonneg⟩
    · rename_i no
      have next : max t (P.rel q n)+q ≤ P.net q (n+1)-after := by rw [net]; linarith
      rw [show P.spend n+P.fee n-(z+0)=P.spend n-z+(P.data q n).w by simp [data]; ring]
      exact ⟨_,_,Play.take oldPlay (next.trans (sub_le_self _ nonneg)),
        by simp only [data]; linarith, relnext,nonneg⟩

def Works (P : Plant) (q : ℝ) (n : ℕ) := ∀ i, i < n → P.rel q i ≤ P.net q (i+1)

theorem valid (h : Works P q n) : Valid (P.data q) n :=
  ⟨fun _ _ le _ => P.mono q le, h, fun i _ => P.fpos i⟩

theorem necessary (h : 0 < q) (p : Play q (P.data q) 0 n bits t z) : P.Works q n := by
  induction p with
  | start => intro i hi; omega
  | @skip n a t z old fit ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i; exact (le_max_right ..).trans fit
    exact ih i e
  | @take n a t z old fit ih =>
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · subst i; exact (le_max_right ..).trans ((le_add_of_nonneg_right h.le).trans fit)
    exact ih i e

def schedule (P : Plant) (q : ℝ) (n : ℕ) :=
  P.fill q n (back q (run q (P.data q) n).trace (P.net q n)) 0

theorem optimal (h : 0 < q) (ok : P.Works q (n+1)) :
    let cost := P.spend (n+1) - total q (P.data q) (n+1)
    Physical P q (n+1) (P.schedule q (n+1)) 0 cost ∧
    ∀ a b z, Physical P q (n+1) a b z → cost ≤ z := by
  obtain ⟨⟨t,f⟩,optimality⟩ := Charge.exact h (t₀:=0) le_rfl (valid ok)
  dsimp only
  have lower : ∀ a b z, Physical P q (n+1) a b z →
      P.spend (n+1) - total q (P.data q) (n+1) ≤ z := by
    intro a b z p
    obtain ⟨s,t,e,_⟩ := closed p
    linarith [optimality _ _ _ e]
  obtain ⟨paid,p,ub⟩ := realize h f 0 le_rfl (P.bpos _) (sub_nonneg.mpr (end_ok f))
  have eq := le_antisymm (lower _ _ _ p) ub
  exact ⟨eq.symm ▸ p,lower⟩

theorem possible (h : 0 < q) :
    (∃ a z, Physical P q n a 0 z) ↔ Works P q n := by
  constructor
  · rintro ⟨a,z,e⟩
    obtain ⟨b,t,p,_⟩ := closed e
    exact necessary h p
  · intro ok
    cases n with
    | zero => exact ⟨_,_,.start⟩
    | succ n => exact ⟨_,_,(optimal h ok).1⟩

theorem overlap {H : ℝ} (cap : P.bound (n+1) ≤ H) :
    (P.data q n).d - (P.data q (n+1)).r ≤ H := by
  simp only [data]
  linarith [P.cap_end q (n+1)]

end Plant
end Charge
