import Charge.IntegralTrace
import Charge.FiniteFold

/-!
An end-to-end list reference algorithm. All state updates below act on
lists and numbers. The ideal Stream operations appear in the simulation
lemmas only. Numeric operations include exact real arithmetic and ceiling.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Finite
open Mark
open _root_.Charge.WW.Stream (Period Decision row unwind)

def clip (Z : ℝ) (L : List Mark) := (byKey 0 Z L).1

def band (q a : ℝ) : List Mark := [⟨0,a,0⟩,⟨q,-a,a*q⟩]

structure Data where
  Z : ℝ
  base : ℝ
  L : List Mark
  previous : Option ℝ
  trace : List Decision

def Data.forget (r : Data) : Stream.Raw :=
  ⟨⟨r.Z,r.base,read r.L⟩,r.previous,r.trace⟩

def initial : Data := ⟨0,0,[],none,[]⟩

def prepare (r : Data) (q p : ℝ) : List Mark :=
  match r.previous with
  | none => r.L
  | some a => clip r.Z (meld r.L (band q (a-p)))

def nextEnd (r : Data) (q : ℝ) (i : Period) := min i.H (r.Z+i.m*q-i.d)

def append (r : Data) (q : ℝ) (i : Period) : Data :=
  let L := prepare r q i.p
  let t := if i.m = 0 then r.Z else feeCut r.Z i.f L
  let out := nextEnd r q i
  let s := shiftDue q i.d (feeUpdate r.Z q i.f i.m L)
  ⟨out,r.base+i.p*i.d+s.2,clip out s.1,some (i.p+i.h),⟨i.d,t,i.m⟩::r.trace⟩

def run (A : Series) (q : ℝ) : ℕ → Data
  | 0 => initial
  | n+1 => append (run A q n) q (row A n)

variable {q a Z p : ℝ} {L : List Mark} {r : Data} {i : Period}

theorem clip_ok (v : ValidRow L) (h : 0 ≤ Z) :
    Supports Z (clip Z L) ∧ (clip Z L).length ≤ L.length + 2 ∧
    ∀ x, read (clip Z L) x = read L (min x Z) := by
  have H := key_rows v h
  have e (x : ℝ) : read (clip Z L) x = read L (min x Z) := (key_read v.1 v.2 h x).1
  refine ⟨⟨H.1,h,?_⟩,(Nat.le_add_right _ _).trans H.2.2,e⟩
  intro x hx
  rw [e x,e Z,min_eq_right hx,min_self]

theorem band_ok (hq : 0 < q) (ha : 0 ≤ a) :
    ValidRow (band q a) ∧ ∀ x, read (band q a) x = a*min q (max 0 x) := by
  constructor
  · simp [band,ValidRow,Ordered,atom,slope,ha,hq.le]
  intro x
  simp only [band,read_cons,read_nil,atPoint,add_zero]
  by_cases hx : 0 < x
  · rw [if_pos hx,max_eq_right hx.le]
    split
    next e => rw [min_eq_left e.le]; ring
    next e => rw [min_eq_right (le_of_not_gt e),add_zero]
  simp [hx,max_eq_left (le_of_not_gt hx),hq.le,not_lt.mpr ((le_of_not_gt hx).trans hq.le)]

theorem prepare_ok (v : Supports r.Z r.L) (hq : 0 < q)
    (hp : ∀ a, r.previous = some a → p ≤ a) :
    Supports r.Z (prepare r q p) ∧ (prepare r q p).length ≤ r.L.length + 4 ∧
    (Frame.mk r.Z r.base (read (prepare r q p))) = Stream.prepare r.forget q p := by
  unfold prepare Stream.prepare Data.forget
  dsimp only
  cases e : r.previous with
  | none => exact ⟨v,Nat.le_add_right _ _,rfl⟩
  | some a =>
    have b := band_ok hq (sub_nonneg.mpr (hp a e))
    have c := clip_ok (v.valid.meld b.1) v.nn
    refine ⟨c.1,?_,?_⟩
    · have h := c.2.1
      rw [(meld_values 0).2.2] at h
      simpa [band] using h
    dsimp only
    congr 1
    funext x
    rw [c.2.2 x,(meld_values _).1,b.2]
    rcases le_total x r.Z with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h,v.flat x h]

theorem step (v : Supports r.Z r.L) (hq : 0 < q)
    (hp : ∀ a, r.previous = some a → i.p ≤ a)
    (hd : 0 ≤ i.d) (hf : 0 ≤ i.f) (he : 0 ≤ nextEnd r q i) :
    let s := append r q i
    Supports s.Z s.L ∧ s.L.length ≤ r.L.length + 12 ∧
    s.forget = Stream.append r.forget q i := by
  have pr := prepare_ok v hq hp
  have ofr := pr.1.fee_ok hq hf i.m
  have sh := shift_spec ofr.1 hq hd
  have c := clip_ok sh.1 he
  refine ⟨c.1,?_,?_⟩
  · have h1 := pr.2.1
    have h2 := ofr.2.1
    have h3 := shift_size ofr.1 hq hd
    have h4 := c.2.1
    dsimp only [append]
    omega
  unfold Stream.append
  rw [← pr.2.2]
  dsimp only [append,Data.forget,Frame.advance]
  rw [← pr.1.feeCut_eq hf r.base,sh.2.1,ofr.2.2]
  congr 2
  funext x
  rw [c.2.2 x,sh.2.2,ofr.2.2]
  simp only [inject,zero_mul,add_zero,nextEnd]

variable {A : Series} {n j : ℕ}

theorem reach (A : Series) (q : ℝ) (n : ℕ) :
    (run A q n).Z = A.reach q n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,append,Series.reach,nextEnd,row,ih]

theorem ready (A : Series) (q : ℝ) (n : ℕ) :
    ∀ a, (run A q n).previous = some a → (row A n).p ≤ a := by
  cases n with
  | zero => simp [run,initial]
  | succ n => simpa only [run,append,row,Option.some.injEq,forall_eq'] using A.ww n

theorem simulate (hq : 0 < q) (h : A.live q n) :
    let s := run A q n
    Supports s.Z s.L ∧ s.L.length ≤ 12*n ∧ s.forget = Stream.run A q n := by
  induction n with
  | zero =>
    exact ⟨⟨⟨trivial,rfl⟩,le_rfl,fun _ _ => rfl⟩,Nat.zero_le _,rfl⟩
  | succ n ih =>
    have H := ih (h.shorten (Nat.le_succ n))
    have he := h _ le_rfl
    rw [← reach,run] at he
    have t := step H.1 hq (ready A q n) (A.demand n) (A.fee n) he
    rw [run,Stream.run,← H.2.2]
    exact ⟨t.1, t.2.1.trans (by rw [Nat.mul_succ]; exact Nat.add_le_add_right H.2.1 _), t.2.2⟩

theorem stop (hq : 0 < q) (h : A.live q n) :
    nextEnd (run A q n) q (row A n) < 0 ↔ ¬ ∃ L c, A.Plan q (n+1) 0 L c := by
  have hs := Stream.stop hq h
  rw [← (simulate hq h).2.2] at hs
  exact hs

theorem space (hq : 0 < q) (h : A.live q n) :
    (run A q n).L.length + (run A q n).trace.length ≤ 13*n := by
  have t := Stream.trace_length A q n
  have r := simulate hq h
  rw [← r.2.2] at t
  change (run A q n).trace.length = n at t
  rw [t]
  have := r.2.1
  omega

theorem optimal (hq : 0 < q) (h : A.live q n) (hj : j ≤ n) :
    let s := run A q j
    A.Plan q j 0 (unwind q s.trace 0) s.base ∧
      ∀ L c, A.Plan q j 0 L c → s.base ≤ c := by
  have hh := Stream.optimal hq h hj
  rw [← (simulate hq (h.shorten hj)).2.2] at hh
  exact hh

theorem integer_optimum (hq : 0 < q) (h : A.live q n) (iq : Stream.Integral q)
    (hd : ∀ i < n, Stream.Integral (A.d i)) :
    let s := run A q n
    let xs := unwind q (s.trace.map Stream.roundCut) 0
    A.Plan q n 0 xs s.base ∧ (∀ v ∈ xs, Stream.Integral v) ∧
      ∀ L c, A.Plan q n 0 L c → s.base ≤ c := by
  have hh := Stream.integer_optimum hq iq hd h
  rw [← (simulate hq h).2.2] at hh
  exact hh

theorem causal {B : Series} (h : ∀ j < n, row A j = row B j) :
    run A q n = run B q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,run,ih (fun i hi => h i (by omega)),h n (by omega)]

end Charge.WW.Finite
