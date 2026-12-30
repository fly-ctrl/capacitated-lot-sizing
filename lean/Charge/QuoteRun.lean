import Charge.QuoteShape

/-! Complete narrow-warehouse recursion for nondecreasing batch tariffs.
    Series supplies the physical data. Its f field is replaced by P. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Quote

structure Data where
  A : Series
  P : ℕ → ℕ → ℝ
  free : ∀ i, P i 0 = 0
  mono : ∀ i, Monotone (P i)

namespace Data

def due (B : Data) (q : ℝ) (i : ℕ) (v b : ℝ) :=
  B.P i (loss q 0 v) + B.A.p i*v + B.A.h i*b

inductive Plan (B : Data) (q : ℝ) : ℕ → ℝ → List ℝ → ℝ → Prop
  | nil : Plan B q 0 0 [] 0
  | step {i b b' v c L} : Plan B q i b L c →
      b + v = B.A.d i + b' → 0 ≤ v → v ≤ B.A.m i*q → 0 ≤ b' → b' ≤ B.A.H i →
      Plan B q (i+1) b' (v::L) (c + B.due q i v b')

def narrow (B : Data) (q : ℝ) (n : ℕ) := ∀ i ≤ n, B.A.reach q i < q

def profile (B : Data) (q : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | i+1 =>
      tilt (cost q (B.A.reach q i) (B.A.m i) (B.profile q i) (B.P i))
        (B.A.d i) (B.A.p i+B.A.h i-B.A.p (i+1)) (B.A.p i*B.A.d i)

def value (B : Data) (q : ℝ) (i : ℕ) (b : ℝ) :=
  B.profile q i b + B.A.p i*b

structure Store where
  g : ℝ → ℝ
  trace : List Saved

def extend (S : Store) (q D Z p h p' : ℝ) (m : ℕ) (C : Three) : Store :=
  let d := save q D Z m S.g C
  let g := fun x =>
    let r := d.back q (x-D)
    C.read (loss q 0 (x-r)) + S.g r
  ⟨tilt g D (p+h-p') (p*D), d :: S.trace⟩

def run (B : Data) (q : ℝ) : ℕ → Store
  | 0 => ⟨fun _ => 0,[]⟩
  | i+1 =>
      extend (B.run q i) q (B.A.d i) (B.A.reach q i) (B.A.p i) (B.A.h i) (B.A.p (i+1))
        (B.A.m i) (sample q (B.A.d i) (B.A.m i) (B.P i))

def unwind (q : ℝ) : List Saved → ℝ → List ℝ
  | [], _ => []
  | d::L, b =>
      let y := d.back q b
      (d.d+b-y) :: unwind q L y

variable {B : Data} {q b c : ℝ} {n i : ℕ} {L : List ℝ}

theorem narrow.shorten (h : B.narrow q n) (hi : i ≤ n) : B.narrow q i :=
  fun j hj => h j (hj.trans hi)

theorem from_bounds (hq : 0 < q) (h : ∀ i < n, B.A.H i < q) : B.narrow q n := by
  intro i hi
  cases i with
  | zero => simpa only [Series.reach] using hq
  | succ i =>
    rw [Series.reach]
    exact lt_of_le_of_lt (min_le_left _ _) (h _ hi)

theorem Plan.mem (h : B.Plan q n b L c) :
    B.A.live q n ∧ 0 ≤ b ∧ b ≤ B.A.reach q n ∧ L.length = n := by
  induction h with
  | nil => simp [Series.live,Series.reach]
  | @step i b b' v c L _ balance _ capacity lo hi ih =>
    obtain ⟨ok,_,bound,len⟩ := ih
    have hb : b' ≤ B.A.reach q (i+1) := by rw [Series.reach]; exact le_min hi (by linarith)
    refine ⟨?_,lo,hb,by simp [len]⟩
    intro j hj
    by_cases he : j = i+1
    · rw [he]
      exact lo.trans hb
    exact ok j (by omega)

theorem valid (hq : 0 < q) (h : B.A.live q n) (hh : B.narrow q n) :
    Shape q (B.A.reach q n) (B.profile q n) := by
  induction n with
  | zero =>
    simp only [Series.reach,profile]
    exact ⟨le_rfl,fun _ => rfl,fun _ _ => le_rfl,fun {x _} _ hu => ⟨x-1,by linarith,hu⟩,
      fun _ _ => le_rfl⟩
  | succ n ih =>
    have v := ih (h.shorten (Nat.le_succ n)) (hh.shorten (Nat.le_succ n))
    rw [profile]
    refine shape hq v (hh _ (Nat.le_succ n)) (B.mono n) (B.A.demand n)
      (sub_nonneg.mpr (B.A.ww n)) _ (h _ le_rfl) (hh _ le_rfl) ?_
    rw [Series.reach]
    linarith [min_le_right (B.A.H n) (B.A.reach q n + B.A.m n*q - B.A.d n)]

theorem next (B : Data) (q : ℝ) (i : ℕ) (hb : 0 ≤ b) :
    B.value q (i+1) b = B.A.p i*B.A.d i + (B.A.p i+B.A.h i)*b +
      cost q (B.A.reach q i) (B.A.m i) (B.profile q i) (B.P i) (B.A.d i+b) := by
  rw [value,profile,tilt_nonneg _ _ _ _ hb]
  ring

theorem Plan.minimal (h : B.Plan q n b L c) (hq : 0 < q) (hh : B.narrow q n) :
    B.value q n b ≤ c := by
  induction h with
  | nil => simp [value,profile]
  | @step i b b' v c L h eq hv cap lo _ ih =>
    obtain ⟨hl,hb,hz,_⟩ := h.mem
    have h' := hh.shorten (Nat.le_succ i)
    have cost_le := (physical (m := B.A.m i) hq (valid hq hl h') (h' _ le_rfl)
      (B.mono i) (add_nonneg (B.A.demand i) lo) (by linarith)).2.2.2.2
      b hb hz (by linarith) (by linarith)
    rw [show B.A.d i+b'-b=v by linarith] at cost_le
    rw [next _ _ _ lo,due]
    have old := ih h'
    rw [value] at old
    linarith [congrArg (B.A.p i * ·) eq]

/-- A threshold for the next row needs the complete old half-line x ≤ Z
    since that is the set in its supremum. -/
def Matches (Z : ℝ) (g l : ℝ → ℝ) := ∀ x ≤ Z, g x = l x

theorem agree_limit {Z : ℝ} {g l : ℝ → ℝ} (H : Matches Z g l)
    (hq : 0 < q) (P : ℕ → ℝ) (m k : ℕ) :
    limit q Z g P m k = limit q Z l P m k := by
  unfold limit threshold
  have seteq : {x | x ≤ Z ∧ delta q g x ≤ P (k+1)-P k} =
               {x | x ≤ Z ∧ delta q l x ≤ P (k+1)-P k} := by
    ext x
    simp only [Set.mem_ofPred_eq,delta]
    by_cases hx : x ≤ Z
    · rw [H x hx,H (x-q) (by linarith)]
    simp [hx]
  rw [seteq]

theorem agree_save {Z : ℝ} {g l : ℝ → ℝ} (H : Matches Z g l)
    (hq : 0 < q) (D : ℝ) (m : ℕ) (C : Three) :
    save q D Z m g C = save q D Z m l C := by
  unfold save
  rw [agree_limit H hq,agree_limit H hq]

theorem profile_exact (hq : 0 < q) (h : B.A.live q n) (hh : B.narrow q n) :
    Matches (B.A.reach q n) (B.run q n).g (B.profile q n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ i ih =>
    have h' := hh.shorten (Nat.le_succ i)
    have l := h.shorten (Nat.le_succ i)
    have W := ih l h'
    have V := valid hq l h'
    have hz := h' _ le_rfl
    intro x hx
    have z := max_le (h _ le_rfl) hx
    have he : B.A.d i+max 0 x ≤ B.A.reach q i+B.A.m i*q := by
      rw [Series.reach] at z
      linarith [(le_min_iff.mp z).2]
    have low : 0 ≤ max 0 x := le_max_left _ _
    have high := z.trans_lt (hh _ le_rfl)
    dsimp only [run,extend,profile,tilt]
    rw [add_sub_cancel_left,agree_save W hq]
    have hq' := sampled_cost hq V hz (B.mono i) (B.A.demand i) low high he
    have hb := saved_back hq V hz (B.mono i) (B.A.demand i) low high he
    have ha := (physical hq V hz (B.mono i) (add_nonneg (B.A.demand i) low) he).2.1
    rw [W _ (hb.trans_le ha),hq']

theorem recover (hq : 0 < q) (h : B.A.live q n) (hh : B.narrow q n)
    (hb : 0 ≤ b) (hz : b ≤ B.A.reach q n) :
    B.Plan q n b (unwind q (B.run q n).trace b) (B.value q n b) := by
  induction n generalizing b with
  | zero =>
    rw [Series.reach] at hz
    rw [le_antisymm hz hb]
    simp only [run,unwind,value,profile,mul_zero,add_zero]
    exact Plan.nil
  | succ i ih =>
    have h' := hh.shorten (Nat.le_succ i)
    have l := h.shorten (Nat.le_succ i)
    have W := profile_exact hq l h'
    have V := valid hq l h'
    have z := h' _ le_rfl
    have high := hz.trans_lt (hh _ le_rfl)
    rw [Series.reach] at hz
    have he : B.A.d i+b ≤ B.A.reach q i+B.A.m i*q := by linarith [(le_min_iff.mp hz).2]
    let x := B.A.d i+b
    let y := choose q (B.A.reach q i) (B.A.m i) (B.profile q i) (B.P i) x
    obtain ⟨h0,hy,h1,h2,_⟩ := physical hq V z (B.mono i) (add_nonneg (B.A.demand i) hb) he
    have eq : B.value q (i+1) b = B.value q i y + B.due q i (x-y) b := by
      rw [next _ _ _ hb,value,due]
      dsimp only [cost,y,x]
      ring
    rw [eq]
    dsimp only [run,extend,unwind]
    rw [agree_save W hq,saved_back hq V z (B.mono i) (B.A.demand i) hb high he]
    exact Plan.step (ih l h' h0 hy) (by dsimp only [save]; ring) h1 h2 hb (le_min_iff.mp hz).1

theorem trace_length (B : Data) (q : ℝ) (n : ℕ) : (B.run q n).trace.length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run,extend,List.length_cons,ih]

theorem optimized (hq : 0 < q) (h : B.A.live q n) (hh : B.narrow q n) (hi : i ≤ n) :
    let s := B.run q i
    B.Plan q i 0 (unwind q s.trace 0) (s.g 0) ∧
      ∀ L c, B.Plan q i 0 L c → s.g 0 ≤ c := by
  have hl := h.shorten hi
  have hn := hh.shorten hi
  have hv := recover hq hl hn (le_refl 0) (h _ hi)
  dsimp only
  rw [profile_exact hq hl hn 0 (h _ hi)]
  refine ⟨by simpa [value] using hv,?_⟩
  intro L c h'
  simpa [value] using h'.minimal hq hn

end Data
end Charge.WW.Quote
