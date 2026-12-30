import Charge.FiniteRun

/-!
Direct folding of an arbitrary list of represented rows. A row of width q
needs at most one split, even if the quotient is very large. Only visited
rows are supplied. Stationary rows can be represented by one complete
unchanged tail. No ordering between rows, or alignment between their
origins and the next demand, is needed for the identities.

This proves the batch operation on finite affine marks. Searching for
the rows and maintaining the trees and their running time are separate.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark.Direct
open Charge.WW.Mark

variable {q D x l b : ℝ} {L : List Mark} {k n : ℕ}

/-- All mass in a piece moves by the same multiple. The upper end is
    excluded. A stationary piece needs no upper bound. -/
structure Piece (q D : ℝ) (L : List Mark) (k : ℕ) : Prop where
  valid : ValidRow L
  count : k ≤ width q D
  low : ∀ x, x ≤ D-k*q → read L x = 0
  high : 0 < k → ∀ x, D-k*q+q ≤ x → read L x = read L D

theorem Piece.full (h : Piece q D L k) (hq : 0 < q) (hx : 0 ≤ x) (hn : n ≤ k) :
    debit q (read L) n (D+x) = n*read L D := by
  induction n with
  | zero => simp [debit]
  | succ n ih =>
    have hn' : (n:ℝ) + 1 ≤ k := by exact_mod_cast hn
    rw [debit_last, ih (by omega), h.high (by omega) (D+x-n*q) (by nlinarith), Nat.cast_succ]
    ring

theorem Piece.tail (h : Piece q D L k) (hq : 0 < q)
    (hx : 0 ≤ x) (hxl : x ≤ q) (hn : k+1 ≤ n) :
    debit q (read L) n (D+x) = k*read L D + read L (D+x-k*q) := by
  induction n, hn using Nat.le_induction with
  | base => rw [debit_last, h.full hq hx le_rfl]
  | succ n hn ih =>
    have hn' : (k:ℝ) + 1 ≤ n := by exact_mod_cast hn
    rw [debit_last,ih,h.low (D+x-n*q) (by nlinarith),add_zero]

theorem Piece.probe (h : Piece q D L k) (hq : 0 < q) (hx : 0 ≤ x) (hxl : x ≤ q) :
    debit q (read L) (width q D) (D+x) = k*read L D + read L (D+x-k*q) := by
  have ext := h.tail hq hx hxl (Nat.succ_le_succ h.count)
  have hz : D+x-(width q D:ℝ)*q ≤ 0 := by
    unfold width
    rw [Nat.cast_succ]
    linarith [reached hq 0 D]
  rw [debit_last, before h.valid.1 hz,add_zero] at ext
  exact ext

theorem Piece.bill (h : Piece q D L k) (hq : 0 < q) :
    debit q (read L) (width q D) D = k*read L D := by
  have e := h.probe hq (x:=0) le_rfl hq.le
  rwa [add_zero,h.low _ le_rfl,add_zero] at e

theorem Piece.mass (h : Piece q D L k) (hq : 0 < q) (x : ℝ) :
    folded q D (read L) x = read L (D+x-k*q) := by
  unfold folded
  split
  next hx =>
    by_cases e : k = 0
    · simp [e]
    have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
    rw [h.high (by omega) (D+x) (by nlinarith), h.high (by omega) (D+x-k*q) (by linarith)]
  next hx =>
    rcases le_total 0 x with h0|h0
    · rw [max_eq_right h0,h.probe hq h0 (le_of_not_ge hx),h.bill hq]
      ring
    · rw [max_eq_left h0,add_zero,sub_self,h.low _ (by linarith)]

/-- Before rebasing at D, the folded row is in the old coordinates. -/
abbrev Output := List Mark × ℝ

def lift (q D : ℝ) (L : List Mark) (k : ℕ) : Output :=
  (L.map (translate (k*q)), k*read L D)

def union (s t : Output) : Output := (meld s.1 t.1,s.2+t.2)

structure Correct (q D : ℝ) (P : Mass) (s : Output) : Prop where
  valid : ValidRow s.1
  paid : s.2 = debit q P (width q D) D
  cumulative : ∀ x, read s.1 (D+x) = folded q D P x

theorem Piece.direct (h : Piece q D L k) (hq : 0 < q) :
    Correct q D (read L) (lift q D L k) := by
  refine ⟨⟨(h.valid.1.translate _).startZero (by positivity),
    by simp [lift,slope_shift,h.valid.2]⟩, (h.bill hq).symm, ?_⟩
  intro x
  simp [lift,translate_read,h.mass hq x]

theorem add_debit (q : ℝ) (P Q : Mass) (n : ℕ) (x : ℝ) :
    debit q (fun y => P y + Q y) n x = debit q P n x + debit q Q n x := by
  induction n generalizing x with
  | zero => simp [debit]
  | succ n ih => simp only [debit,ih]; ring

theorem Correct.merge {P Q : Mass} {s t : Output}
    (hp : Correct q D P s) (ht : Correct q D Q t) :
    Correct q D (fun x => P x + Q x) (union s t) := by
  refine ⟨hp.valid.meld ht.valid,?_,?_⟩
  · simp [union,hp.paid,ht.paid,add_debit]
  intro x
  simp only [union,(meld_values _).1,hp.cumulative,ht.cumulative,folded]
  split
  · rfl
  rw [add_debit,add_debit]
  ring

/-- A row can start to the left of the stock origin. Its first
    nonnegative coordinate is then inside that first row. -/
structure Window (q l : ℝ) (L : List Mark) : Prop where
  valid : ValidRow L
  near : -q ≤ l
  lower : ∀ x, x ≤ l → read L x = 0
  upper : ∀ x y, l+q ≤ x → l+q ≤ y → read L x = read L y

theorem Window.pieces (w : Window q l L) (hq : 0 < q) (h : loss q l D = k+1) :
    let t := max 0 (D-k*q)
    Piece q D (byKey 0 t L).1 (k+1) ∧ Piece q D (byKey 0 t L).2 k := by
  let t : ℝ := max 0 (D-k*q)
  have ht : 0 ≤ t := le_max_left _ _
  have hy : D-k*q ≤ t := le_max_right _ _
  have start := reached hq l D
  rw [h,Nat.cast_succ] at start
  have next : l+k*q < D := lt_of_not_ge (fun hn => by
    have e := (loss_le hq l D k).mpr hn
    omega)
  have count : k+1 ≤ width q D := by
    rw [← h,width,loss_le hq,Nat.cast_succ]
    linarith [w.near,reached hq 0 D]
  have sp := key_rows w.valid ht
  have eq := key_read w.valid.1 w.valid.2 ht
  have nn : 0 ≤ (k:ℝ)*q := by positivity
  refine ⟨⟨sp.1,count,?_,?_⟩,⟨sp.2.1,by omega,?_,?_⟩⟩
  · intro x hx
    rw [(eq x).1]
    apply w.lower
    rw [Nat.cast_succ] at hx
    exact (min_le_left x t).trans (by linarith)
  · intro _ x hx
    rw [(eq x).1,(eq D).1]
    rw [Nat.cast_succ] at hx
    by_cases h0 : 0 ≤ D-k*q
    · have he : t = D-k*q := max_eq_right h0
      rw [min_eq_right (by linarith : t ≤ x),min_eq_right (by linarith : t ≤ D)]
    · have he : t = 0 := max_eq_left (le_of_not_ge h0)
      rw [before w.valid.1 ((min_le_right x t).trans he.le),
          before w.valid.1 ((min_le_right D t).trans he.le)]
  · intro x hx
    rw [(eq x).2,min_eq_left (hx.trans hy),sub_self]
  · intro hk x hx
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hqk : q ≤ (k:ℝ)*q := by nlinarith
    have ht' : t ≤ l+q := max_le (by linarith [w.near]) (by linarith)
    have hxd : l+q ≤ x := by linarith
    have hd : l+q ≤ D := by linarith
    rw [(eq x).2,(eq D).2,w.upper x D hxd hd,
      min_eq_right (ht'.trans hxd),min_eq_right (ht'.trans hd)]

structure Row where
  origin : ℝ
  marks : List Mark

def move (q D : ℝ) (r : Row) : Output :=
  match loss q r.origin D with
  | 0 => (r.marks,0)
  | k+1 =>
    let s := byKey 0 (max 0 (D-k*q)) r.marks
    union (lift q D s.1 (k+1)) (lift q D s.2 k)

theorem stationary (v : ValidRow L) (hq : 0 < q) (h : ∀ x, x ≤ D → read L x = 0) :
    Correct q D (read L) (L,0) := by
  have P : Piece q D L 0 := by
    refine ⟨v,Nat.zero_le _,?_,by simp⟩
    simpa using h
  exact ⟨v,by simpa using (P.bill hq).symm,fun x => by simpa using (P.mass hq x).symm⟩

theorem row_correct {r : Row} (w : Window q r.origin r.marks) (hq : 0 < q) :
    Correct q D (read r.marks) (move q D r) ∧ (move q D r).1.length ≤ r.marks.length+2 := by
  unfold move
  cases h : loss q r.origin D with
  | zero => exact ⟨stationary w.valid hq (fun x hx => w.lower x (hx.trans ((loss_zero hq _ _).mp h))),by simp⟩
  | succ k =>
    have pieces := w.pieces hq h
    have c := (pieces.1.direct hq).merge (pieces.2.direct hq)
    have t : 0 ≤ max 0 (D-k*q) := le_max_left _ _
    have e := key_read w.valid.1 w.valid.2 t
    rw [show (fun x => read (byKey 0 (max 0 (D-k*q)) r.marks).1 x +
        read (byKey 0 (max 0 (D-k*q)) r.marks).2 x) = read r.marks by
          funext x
          rw [(e x).1,(e x).2]
          ring] at c
    refine ⟨c,?_⟩
    simp only [union,lift,(meld_values 0).2.2,List.length_map]
    exact (key_rows w.valid t).2.2

def total : List Row → Mass
  | [] => fun _ => 0
  | r::rs => fun x => read r.marks x + total rs x

def volume : List Row → ℕ
  | [] => 0
  | r::rs => r.marks.length + volume rs

def scan (q D : ℝ) (tail : List Mark) : List Row → Output
  | [] => (tail,0)
  | r::rs => union (move q D r) (scan q D tail rs)

theorem scan_correct (rs : List Row) (h : ∀ r ∈ rs, Window q r.origin r.marks)
    (tail : List Mark) (v : ValidRow tail) (rest : ∀ x, x ≤ D → read tail x = 0)
    (hq : 0 < q) :
    Correct q D (fun x => total rs x + read tail x) (scan q D tail rs) ∧
    (scan q D tail rs).1.length ≤ volume rs + 2*rs.length + tail.length := by
  induction rs with
  | nil =>
    simp only [total,zero_add,scan,List.length_nil,volume,mul_zero,le_refl,and_true]
    exact stationary v hq rest
  | cons r rs ih =>
    have a := row_correct (D:=D) (h r List.mem_cons_self) hq
    have e := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    constructor
    · simpa only [total,scan,add_assoc] using a.1.merge e.1
    · simp only [scan,union,(meld_values 0).2.2,List.length_cons,volume]
      have := a.2
      have := e.2
      omega

def sparse (q D : ℝ) (rs : List Row) (tail : List Mark) : Output :=
  let s := scan q D tail rs
  (rebase D s.1,s.2)

/-- Equality with the repeated finite fold. No empty gap is enumerated.
    The length estimate counts marks, not traversal time or allocations. -/
theorem equivalence (rs : List Row) (h : ∀ r ∈ rs, Window q r.origin r.marks)
    (tail : List Mark) (v : ValidRow tail) (rest : ∀ x, x ≤ D → read tail x = 0)
    (hL : ValidRow L) (repr : ∀ x, read L x = total rs x + read tail x)
    (hq : 0 < q) (hd : 0 ≤ D) :
    ValidRow (sparse q D rs tail).1 ∧
    (sparse q D rs tail).2 = (shiftDue q D L).2 ∧
    read (sparse q D rs tail).1 = read (shiftDue q D L).1 ∧
    (sparse q D rs tail).1.length ≤ volume rs + 2*rs.length + tail.length + 2 := by
  have main := scan_correct rs h tail v rest hq
  have c := main.1
  rw [← funext repr] at c
  have hz := c.cumulative 0
  rw [add_zero,folded,if_neg (not_le.mpr hq),max_self,add_zero,sub_self] at hz
  have r := rebase_spec c.valid hd hz
  have slow := shift_spec hL hq hd
  refine ⟨r.1,c.paid.trans slow.2.1.symm,?_,?_⟩
  · funext x
    rcases le_total 0 x with hx|hx
    · rw [slow.2.2]
      exact (r.2 x hx).trans (c.cumulative x)
    exact (before r.1.1 hx).trans (before slow.1.1 hx).symm
  · have a := (key_rows c.valid hd).2.2
    have b := main.2
    simp only [sparse,rebase,List.length_map]
    omega

/-- A zero-mass complete row can be omitted, even with coincident marks. -/
theorem nonneg (v : ValidRow L) (x : ℝ) : 0 ≤ read L x := by
  rcases le_total 0 x with h|h
  · simpa using lower v.1 (by simp [v.2]) h
  exact (before v.1 h).symm.le

theorem empty_row (v : ValidRow L) (ht : 0 ≤ x) (e : read L x = 0) (y : ℝ) :
    read (byKey 0 x L).1 y = 0 := by
  have eq := key_read v.1 v.2 ht
  rw [(eq y).1]
  rcases le_total x y with h|h
  · rw [min_eq_right h,e]
  rw [min_eq_left h]
  rcases le_total 0 y with h0|h0
  · have b := nonneg (key_rows v h0).2.1 x
    rw [(key_read v.1 v.2 h0 x).2,min_eq_right h,e] at b
    exact le_antisymm (by linarith) (nonneg v y)
  exact before v.1 h0

/-- A representation exists for every valid input and every initial lattice
    offset in [-q,0]. This existence proof may consider empty cells. -/
theorem decomposition (v : ValidRow L) (hq : 0 < q) (hl : -q ≤ l)
    (bot : ∀ x, x ≤ l → read L x = 0) (n : ℕ) :
    ∃ (rs : List Row) (tail : List Mark),
    (∀ r ∈ rs, Window q r.origin r.marks ∧ 0 < read r.marks (r.origin+q)) ∧
    ValidRow tail ∧ (∀ x, x ≤ l+n*q → read tail x = 0) ∧
    (∀ x, read L x = total rs x + read tail x) ∧ rs.length ≤ n := by
  induction n generalizing L l with
  | zero => exact ⟨[],L,by simp,v,by simpa using bot,by simp [total],le_rfl⟩
  | succ n ih =>
    have ht : 0 ≤ l+q := by linarith
    have a := key_rows v ht
    have eq := key_read v.1 v.2 ht
    have b (x : ℝ) (hx : x ≤ l+q) : read (byKey 0 (l+q) L).2 x = 0 := by
      rw [(eq x).2,min_eq_left hx,sub_self]
    obtain ⟨rs, tail, rows, v', top, repr, len⟩ := ih a.2.1 (by linarith) b
    have stop : ∀ x, x ≤ l+↑(n+1)*q → read tail x = 0 := by
      intro y hy
      apply top
      push_cast at hy
      linarith
    have tot (x : ℝ) : read L x =
        read (byKey 0 (l+q) L).1 x + (total rs x + read tail x) := by
      rw [← repr,(eq x).1,(eq x).2]
      ring
    rcases (nonneg v (l+q)).eq_or_lt with e|e
    · refine ⟨rs,tail,rows,v',stop,?_,Nat.le_succ_of_le len⟩
      intro x
      simpa only [empty_row v ht e.symm x,zero_add] using tot x
    have w : Window q l (byKey 0 (l+q) L).1 := by
      refine ⟨a.1,hl,?_,?_⟩
      · intro x hx
        rw [(eq x).1,bot _ ((min_le_left x _).trans hx)]
      intro x y hx hy
      rw [(eq x).1,(eq y).1,min_eq_right hx,min_eq_right hy]
    refine ⟨⟨l,(byKey 0 (l+q) L).1⟩::rs,tail,?_,v',stop,?_,Nat.succ_le_succ len⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact ⟨w,by simpa only [(eq _).1,min_self] using e⟩
      exact rows r hr
    intro x
    simpa only [total,add_assoc] using tot x

theorem every_input (v : ValidRow L) (hq : 0 < q) (hd : 0 ≤ D)
    (hl : -q ≤ l) (hl' : l ≤ 0) :
    ∃ (rs : List Row) (tail : List Mark),
      (∀ r ∈ rs, Window q r.origin r.marks ∧ 0 < read r.marks (r.origin+q)) ∧
      ValidRow tail ∧ (∀ x, x ≤ D → read tail x = 0) ∧
      (∀ x, read L x = total rs x + read tail x) ∧
      ValidRow (sparse q D rs tail).1 ∧
      (sparse q D rs tail).2 = (shiftDue q D L).2 ∧
      read (sparse q D rs tail).1 = read (shiftDue q D L).1 := by
  obtain ⟨rs,tail,rows,vt,top,repr,_⟩ :=
    decomposition v hq hl (fun _ hx => before v.1 (hx.trans hl')) (loss q l D)
  have rest (x : ℝ) (hx : x ≤ D) := top x (hx.trans (reached hq l D))
  have e := equivalence rs (fun r hr => (rows r hr).1) tail vt rest v repr hq hd
  exact ⟨rs,tail,rows,vt,rest,repr,e.1,e.2.1,e.2.2.1⟩

end Charge.WW.Mark.Direct

namespace Charge.WW.DirectRun
open Mark Mark.Direct
open _root_.Charge.WW.Stream (Period row unwind)
open _root_.Charge.WW.Finite (Data initial nextEnd prepare)

def input (r : Data) (q : ℝ) (i : Period) :=
  feeUpdate r.Z q i.f i.m (prepare r q i.p)

/-- A choice of the rows as supplied by the outer structure. The unchanged
    suffix need not be expanded to justify this condition. -/
structure Layout (q D : ℝ) (L : List Mark) (rs : List Direct.Row) (t : List Mark) : Prop where
  good : ∀ r ∈ rs, Window q r.origin r.marks
  suffix : ValidRow t
  fixed : ∀ x, x ≤ D → read t x = 0
  parts : ∀ x, read L x = total rs x + read t x

def next (r : Data) (q : ℝ) (i : Period) (rs : List Direct.Row) (t : List Mark) : Data :=
  let offered := prepare r q i.p
  let τ := if i.m = 0 then r.Z else feeCut r.Z i.f offered
  let z := nextEnd r q i
  let s := sparse q i.d rs t
  ⟨z,r.base+i.p*i.d+s.2,Finite.clip z s.1,some (i.p+i.h),⟨i.d,τ,i.m⟩::r.trace⟩

variable {A : Series} {q : ℝ} {r : Data} {n : ℕ} {rs : List Direct.Row} {t : List Mark} {i : Period}

theorem direct_step (v : Supports r.Z r.L) (hq : 0 < q)
    (hp : ∀ a, r.previous = some a → i.p ≤ a)
    (hd : 0 ≤ i.d) (hf : 0 ≤ i.f) (he : 0 ≤ nextEnd r q i)
    (layout : Layout q i.d (input r q i) rs t) :
    let out := next r q i rs t
    Supports out.Z out.L ∧ out.forget = Stream.append r.forget q i := by
  have pr := Finite.prepare_ok v hq hp
  have H : ValidRow (input r q i) := (pr.1.fee_ok hq hf i.m).1
  have b := equivalence rs layout.good t layout.suffix layout.fixed H layout.parts hq hd
  have s := Finite.clip_ok b.1 he
  have slow := Finite.clip_ok (shift_spec H hq hd).1 he
  have eq : Mark.read (Finite.clip (nextEnd r q i) (sparse q i.d rs t).1) =
      Mark.read (Finite.clip (nextEnd r q i) (shiftDue q i.d (input r q i)).1) := by
    funext x
    rw [s.2.2 x, slow.2.2 x, b.2.2.1]
  refine ⟨s.1,?_⟩
  rw [← (Finite.step v hq hp hd hf he).2.2]
  dsimp only [next,Finite.append,Data.forget]
  rw [eq,b.2.1]
  rfl

inductive Follows (A : Series) (q : ℝ) : ℕ → Data → Prop
  | start : Follows A q 0 initial
  | add {n : ℕ} {r : Data} {rs : List Direct.Row} {t : List Mark} :
      Follows A q n r →
      Layout q (A.d n) (input r q (row A n)) rs t →
      Follows A q (n+1) (next r q (row A n) rs t)

theorem usable (h : A.live q (n+1)) (e : r.forget = Stream.run A q n) :
    (∀ a, r.previous = some a → (row A n).p ≤ a) ∧ 0 ≤ nextEnd r q (row A n) := by
  constructor
  · have u : r.previous = (Stream.run A q n).previous :=
      congrArg Stream.Raw.previous e
    rw [u]
    cases n with
    | zero => simp [Stream.run,Stream.initial]
    | succ n => simpa only [Stream.run,Stream.append,row,Option.some.injEq,forall_eq'] using A.ww n
  have z : r.Z = A.reach q n :=
    (congrArg (fun s => s.frame.Z) e).trans (Stream.reach A q n)
  simpa only [nextEnd,row,z,Series.reach] using h _ le_rfl

theorem refines (hq : 0 < q) (h : A.live q n) (run : Follows A q n r) :
    Supports r.Z r.L ∧ r.forget = Stream.run A q n := by
  induction run with
  | start => exact ⟨⟨⟨trivial,rfl⟩,le_rfl,fun _ _ => rfl⟩,rfl⟩
  | @add n state rs t _ layout ih =>
    have old := ih (h.shorten (Nat.le_succ n))
    have ok := usable h old.2
    rw [Stream.run, ← old.2]
    exact direct_step old.1 hq ok.1 (A.demand n) (A.fee n) ok.2 layout

theorem realizable (hq : 0 < q) (h : A.live q n) : ∃ r, Follows A q n r := by
  induction n with
  | zero => exact ⟨initial,.start⟩
  | succ n ih =>
    have prev := h.shorten (Nat.le_succ n)
    obtain ⟨s,run⟩ := ih prev
    have old := refines hq prev run
    have ok := usable h old.2
    have pr := Finite.prepare_ok old.1 hq ok.1
    have valid : ValidRow (input s q (row A n)) :=
      (pr.1.fee_ok hq (A.fee n) (A.m n)).1
    obtain ⟨rs,t,w,v,f,e,_⟩ := every_input valid hq (A.demand n) (l:=0) (by linarith) le_rfl
    exact ⟨_,.add run (rs:=rs) (t:=t) ⟨fun r hr => (w r hr).1,v,f,e⟩⟩

/-- Any admissible choices of row decompositions give the same optimal
    physical value and recovery. No list-size or time claim is inherited. -/
theorem optimal (hq : 0 < q) (h : A.live q n) (run : Follows A q n r) :
    A.Plan q n 0 (unwind q r.trace 0) r.base ∧ ∀ L c, A.Plan q n 0 L c → r.base ≤ c := by
  have opt := Stream.optimal hq h le_rfl
  rw [← (refines hq h run).2] at opt
  exact opt

end Charge.WW.DirectRun
