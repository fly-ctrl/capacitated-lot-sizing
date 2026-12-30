import Charge.Coalesce

/-!
A finite-list reference fold. At each round debit the prefix before D,
move that prefix by one q and merge it with the rest. This intentionally
uses more rounds than the algorithm that skips empty rows.
-/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Mark

variable {q D x b : ℝ} {L : List Mark}

def liftOnce (q D : ℝ) (L : List Mark) :=
  let s := byKey 0 D L
  combine (meld (s.1.map (translate q)) s.2)

theorem lift_spec (v : ValidRow L) (hq : 0 < q) (hd : 0 ≤ D) :
    ValidRow (liftOnce q D L) ∧
    ∀ x, read (liftOnce q D L) x = read L (min (x-q) D) +
      (read L x - read L (min x D)) := by
  have h := key_rows v hd
  have l := h.1.1.translate q
  have l' : ValidRow ((byKey 0 D L).1.map (translate q)) :=
    ⟨l.startZero (by linarith), by rw [slope_shift,h.1.2]⟩
  refine ⟨(l'.meld h.2.1).combine,?_⟩
  intro x
  unfold liftOnce
  dsimp only
  rw [(combine_value _ _).2,(meld_values _).1,translate_read,(key_read v.1 v.2 hd _).1,(key_read v.1 v.2 hd _).2]

def rounds (q D : ℝ) (L : List Mark) : ℕ → List Mark × ℝ
  | 0 => (L,0)
  | k+1 =>
    let s := rounds q D L k
    (liftOnce q D s.1, s.2 + read s.1 D)

theorem rounds_space (hq : 0 < q) (hd : 0 ≤ D) (v : ValidRow L) (k : ℕ) :
    let R := (rounds q D L k).1
    ValidRow R ∧ weigh (keep q D) R ≤ weigh (keep q D) L ∧ R.length ≤ L.length + 2 := by
  induction k with
  | zero => exact ⟨v,le_rfl,Nat.le_add_right _ _⟩
  | succ k ih =>
    let S := (rounds q D L k).1
    let T := meld ((byKey 0 D S).1.map (translate q)) (byKey 0 D S).2
    have a := key_rows ih.1 hd
    have v' : ValidRow ((byKey 0 D S).1.map (translate q)) :=
      ⟨(a.1.1.translate q).startZero (by linarith), by rw [slope_shift,a.1.2]⟩
    have u : ValidRow T := v'.meld a.2.1
    have e : weigh (keep q D) T ≤ weigh (keep q D) S := by
      unfold T
      rw [weigh_meld]
      exact weigh_lift hq 0 S
    have w := (weigh_combine (keep q D) T).trans (e.trans ih.2.1)
    exact ⟨u.combine,w,(length_le q D (combine_order u.1).2).trans
      (Nat.add_le_add_right (w.trans (weigh_le q D L)) 2)⟩

theorem debit_last (q x : ℝ) (P : Mass) (k : ℕ) :
    debit q P (k+1) x = debit q P k x + P (x-k*q) := by
  induction k generalizing x with
  | zero => simp [debit]
  | succ k ih =>
    rw [debit,ih, debit,Nat.cast_succ,← add_assoc]
    congr 2
    ring

/-- The interval with moving and stationary preimages includes both ends. -/
structure Tracks (q D : ℝ) (L : List Mark) (k : ℕ) (s : List Mark × ℝ) : Prop where
  valid : ValidRow s.1
  paid : s.2 = debit q (read L) k D
  front : ∀ x, x ≤ D → read s.1 x = read L (x-k*q)
  back : ∀ x, D+q ≤ x → read s.1 x = read L x
  middle : ∀ x, D ≤ x → x ≤ D+q →
    read s.1 x = debit q (read L) (k+1) x - debit q (read L) k D

theorem tracks (v : ValidRow L) (hq : 0 < q) (hd : 0 ≤ D) (k : ℕ) :
    Tracks q D L k (rounds q D L k) := by
  induction k with
  | zero =>
    refine ⟨v,rfl,?_,?_,?_⟩ <;> intros <;> simp [rounds,debit]
  | succ k ih =>
    have hi := lift_spec ih.valid hq hd
    rw [rounds]
    refine ⟨hi.1,?_,?_,?_,?_⟩ <;> dsimp only
    · rw [ih.paid,ih.front D le_rfl,debit_last]
    · intro y hy
      rw [hi.2 y,min_eq_left (by linarith : y-q ≤ D),min_eq_left hy,sub_self,add_zero,
          ih.front _ (by linarith),Nat.cast_succ]
      congr 1
      ring
    · intro y hy
      rw [hi.2 y,min_eq_right (by linarith : D ≤ y-q),
          min_eq_right (by linarith : D ≤ y),ih.back y hy]
      ring
    · intro y h1 h2
      rw [hi.2 y,min_eq_left (by linarith : y-q ≤ D),min_eq_right h1,
          ih.middle y h1 h2,ih.front D le_rfl,ih.front _ (by linarith),
          debit_last q y _ (k+1),debit_last q D _ k,Nat.cast_succ]
      rw [show y-q-k*q = y-(k+1:ℝ)*q by ring]
      ring

def rebase (D : ℝ) (L : List Mark) := (byKey 0 D L).2.map (translate (-D))

theorem rebase_spec (v : ValidRow L) (hd : 0 ≤ D) (h0 : read L D = 0) :
    ValidRow (rebase D L) ∧ ∀ x, 0 ≤ x → read (rebase D L) x = read L (D+x) := by
  have e := byKey_spec (b:=0) v.1 (by simp [v.2]) hd
  have h := (key_rows v hd).2.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · simpa [rebase] using e.right.translate (-D)
  · rw [rebase,slope_shift,h.2]
  intro x hx
  rw [rebase,translate_read,sub_neg_eq_add,add_comm x D,(key_read v.1 v.2 hd _).2,
      min_eq_right (by linarith : D ≤ D+x),h0,sub_zero]

def shiftDue (q D : ℝ) (L : List Mark) :=
  let s := rounds q D L (width q D)
  (rebase D s.1, s.2)

theorem shift_size (v : ValidRow L) (hq : 0 < q) (hd : 0 ≤ D) :
    (shiftDue q D L).1.length ≤ L.length + 4 := by
  have t := rounds_space hq hd v (width q D)
  have s := (key_rows t.1 hd).2.2
  simp only [shiftDue,rebase,List.length_map]
  have := t.2.2
  omega

theorem shift_spec (v : ValidRow L) (hq : 0 < q) (hd : 0 ≤ D) :
    ValidRow (shiftDue q D L).1 ∧
    (shiftDue q D L).2 = debit q (read L) (width q D) D ∧
    read (shiftDue q D L).1 = folded q D (read L) := by
  have t := tracks v hq hd (width q D)
  have zero : ∀ y, y ≤ D+q → read L (y-width q D * q) = 0 := by
    intro y hy
    apply before v.1
    unfold width
    rw [Nat.cast_succ]
    linarith [reached hq 0 D]
  have h0 := (t.front D le_rfl).trans (zero D (by linarith))
  have hr := rebase_spec t.valid hd h0
  refine ⟨hr.1,t.paid,?_⟩
  funext y
  unfold folded
  by_cases hy : 0 ≤ y
  · rw [shiftDue]
    dsimp only
    rw [hr.2 y hy]
    split
    next hb => exact t.back _ (by linarith)
    next hb =>
      rw [t.middle _ (by linarith) (by linarith),debit_last,
          zero _ (by linarith),add_zero,max_eq_right hy]
  rw [shiftDue]
  dsimp only
  rw [before hr.1.1 (le_of_not_ge hy),if_neg (by linarith : ¬q ≤ y),
      max_eq_left (le_of_not_ge hy),add_zero,sub_self]

end Charge.WW.Mark
