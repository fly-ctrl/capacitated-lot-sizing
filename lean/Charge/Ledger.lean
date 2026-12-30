import Charge.Plan

/-!
Origin, last binding cap and the ghost list of unabsorbed unit increments.
A cap crossing can erase any number of credits in one step.
-/
set_option autoImplicit false
noncomputable section
namespace Charge

def room (q : ℝ) (A : Input) (a c : ℕ) : ℕ :=
  ⌊((A c).d-(A a).r)/q⌋₊

def rent (q : ℝ) (A : Input) (p : Site) : ℕ :=
  match p.c with
  | some c => room q A p.a c
  | none => 0

def inside (p : Site) (j : ℕ) : Prop :=
  match p.c with
  | some c => p.a ≤ j ∧ j ≤ c
  | none => False

instance (p : Site) (j : ℕ) : Decidable (inside p j) := by
  unfold inside; cases p.c <;> infer_instance

def base (j : ℕ) (p : Site) : ℝ := if inside p j then 1 else 0
def pending (j : ℕ) (p : Site) : ℝ := if j ∈ p.tail then 1 else 0
def share (j : ℕ) (p : Site) := base j p + pending j p

structure Sound (q : ℝ) (A : Input) (n : ℕ) (p : Site) : Prop where
  origin : p.a ≤ n
  last : ∀ c, p.c = some c → p.a ≤ c ∧ c < n
  range : ∀ j ∈ p.tail, p.a ≤ j ∧ j < n ∧ ∀ c, p.c = some c → c < j
  once : p.tail.Nodup
  balance : p.k = (rent q A p : ℝ) + p.tail.length
  position : p.y = (A p.a).r + p.k*q

variable {q : ℝ} {A : Input} {n i j : ℕ} {p : Site}

theorem seed_ok (q : ℝ) (A : Input) (n : ℕ) :
    Sound q A n (seed n (A n).r) := by
  constructor <;> simp [seed,rent]

theorem Sound.next (h : Sound q A n p) : Sound q A (n+1) p := by
  refine ⟨Nat.le.step h.origin,?_,?_,h.once,h.balance,h.position⟩
  · intro c e; obtain ⟨u,v⟩ := h.last c e; exact ⟨u,by omega⟩
  · intro j hj; obtain ⟨u,v,w⟩ := h.range j hj; exact ⟨u,by omega,w⟩

theorem Sound.lifted (h : Sound q A n p) : Sound q A (n+1) (lift q n p) := by
  refine ⟨h.next.origin,h.next.last,?_,?_,?_,?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j
      exact ⟨h.origin,by omega,fun c e => (h.last c e).2⟩
    exact h.next.range j e
  · exact List.nodup_cons.mpr ⟨fun e => Nat.lt_irrefl n (h.range n e).2.1,h.once⟩
  · simp only [lift,rent,List.length_cons,Nat.cast_add,Nat.cast_one]
    have e := h.balance
    unfold rent at e
    linarith
  · simp only [lift]
    linarith [h.position]

theorem room_spec (hq : 0 < q) {a c : ℕ} (hd : (A a).r ≤ (A c).d)
    (m : ℕ) : m ≤ room q A a c ↔ (A a).r + m*q ≤ (A c).d := by
  rw [room,Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr hd) hq.le),le_div_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem folded_credit (hq : 0 < q) (h : Sound q A (i+1) p)
    (ha : (A p.a).r ≤ (A i).d) (hd : (A i).d < p.y) :
    p.k - loss q (A i).d p.y = (room q A p.a i : ℝ) := by
  let m := rent q A p + p.tail.length
  let l := loss q (A i).d p.y
  have hm : p.k = m := by simp only [m,Nat.cast_add,h.balance]
  have hl : l ≤ m := by
    unfold l
    rw [loss_le hq]
    rw [← hm]
    linarith [h.position]
  have hleft := reached hq (A i).d p.y
  have hright := just_short hq hd
  change p.y ≤ (A i).d + l*q at hleft
  change (A i).d < p.y - l*q + q at hright
  have lo : m-l ≤ room q A p.a i := by
    rw [room_spec hq ha, Nat.cast_sub hl, ← hm]
    linarith [h.position]
  have hi : ¬m-l+1 ≤ room q A p.a i := by
    rw [room_spec hq ha, Nat.cast_add, Nat.cast_one, Nat.cast_sub hl, ← hm]
    linarith [h.position]
  rw [show room q A p.a i = m-l by omega,Nat.cast_sub hl,← hm]

theorem Sound.clipped (hq : 0 < q) (v : Valid A (i+1)) (h : Sound q A (i+1) p)
    (hi : p.a ≤ i) : Sound q A (i+1) (clip q (A i).d i p) := by
  have ha := (v.order p.a i hi (by omega)).trans (v.fits i (by omega))
  unfold clip
  split
  · exact h
  rename_i d
  dsimp only
  refine ⟨h.origin,?_,?_,by simp,?_,?_⟩
  · intro c e; simp only [Option.some.injEq] at e; subst c; exact ⟨hi,by omega⟩
  · simp
  · simpa [rent] using folded_credit hq h ha (lt_of_not_ge d)
  · dsimp only; linarith [h.position]


theorem inside_info (h : Sound q A n p) (hj : inside p j) :
    p.a ≤ j ∧ j < n ∧ j ∉ p.tail := by
  unfold inside at hj
  cases e : p.c with
  | none => simp [e] at hj
  | some c =>
    simp only [e] at hj
    have l := h.last c e
    exact ⟨hj.1,by omega,fun t => (Nat.not_lt_of_ge hj.2) ((h.range _ t).2.2 c e)⟩

theorem Sound.no_share (h : Sound q A n p) (le : n ≤ j) : share j p = 0 := by
  have u : ¬inside p j := fun e => Nat.not_lt_of_ge le (inside_info h e).2.1
  have t : j ∉ p.tail := fun e => Nat.not_lt_of_ge le (h.range _ e).2.1
  simp [share,base,pending,u,t]

theorem share_seed (j i : ℕ) (r : ℝ) : share j (seed i r) = 0 := by
  simp [seed,share,base,pending,inside]

theorem share_lift (h : Sound q A n p) (j : ℕ) :
    share j (lift q n p) = share j p + (if j=n then 1 else 0) := by
  have e : n ∉ p.tail := fun t => Nat.lt_irrefl n (h.range _ t).2.1
  have t : base j (lift q n p) = base j p := by
    unfold base
    by_cases b : inside p j
    · rw [if_pos (show inside (lift q n p) j from b),if_pos b]
    · rw [if_neg (show ¬inside (lift q n p) j from b),if_neg b]
  unfold share pending
  rw [t]
  by_cases eq : j=n
  · subst j; simp [lift,e]
  · simp [lift,eq]

theorem share_clip (h : Sound q A (i+1) p) (j : ℕ) :
    share j p ≤ share j (clip q (A i).d i p) := by
  unfold clip
  split
  · exact le_rfl
  by_cases he : inside p j
  · obtain ⟨a,b,c⟩ := inside_info h he
    have le : j ≤ i := by omega
    simp only [share,base,pending,if_pos he,if_neg c]
    simp [inside,a,le]
  by_cases ht : j ∈ p.tail
  · obtain ⟨a,b,_⟩ := h.range _ ht
    have le : j ≤ i := by omega
    simp only [share,base,pending,if_neg he,if_pos ht]
    simp [inside,a,le]
  simp only [share,base,pending,if_neg he,if_neg ht]
  by_cases b : p.a ≤ j ∧ j ≤ i <;> simp [inside,b]

def Legal (q : ℝ) (A : Input) (n : ℕ) (L : Bag) :=
  ∀ t ∈ L, Sound q A n t.p

variable {L : Bag} {a : Deal}

theorem moved_sound (h : Legal q A i L) (prop : Proper i (A i).r (A i).w L a)
    (t : Token) (ht : t ∈ a.up) : Sound q A i t.p := by
  rcases prop.fromUp t ht with e|⟨s,hs,e⟩
  · rw [e]; exact seed_ok _ _ _
  rw [e]; exact h _ hs

theorem raised_sound (h : Legal q A i L) (prop : Proper i (A i).r (A i).w L a)
    (t : Token) (ht : t ∈ raised q i a) : Sound q A (i+1) t.p ∧ t.p.a ≤ i := by
  rcases List.mem_append.mp ht with m|s
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    have su := moved_sound h prop _ hu
    exact ⟨su.lifted,su.origin⟩
  obtain ⟨u,hu,e⟩ := prop.fromStay t s
  rw [e]
  exact ⟨(h u hu).next,(h u hu).origin⟩

theorem run_legal (hq : 0 < q) (v : Valid A n) :
    Legal q A n (run q A n).labels := by
  induction n with
  | zero => simp [Legal,run]
  | succ n ih =>
    have g := v.shorten (Nat.le_succ n)
    intro t ht
    simp only [run,step] at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨s,e⟩ := raised_sound (ih g)
      (allocate_spec n (A n).r (v.nn n (by omega)) (run_pos q g)) u hu
    exact Sound.clipped hq v s e

theorem allocation (h : Legal q A i L) (prop : Proper i (A i).r (A i).w L a) (j : ℕ) :
    amount (raised q i a) (share j) =
    amount L (share j) + (if j=i then (A i).w else 0) := by
  rw [raised,amt_append,amt_act,prop.account _ (share_seed ..)]
  have e : amount a.up (fun p => share j (lift q i p)) =
      amount a.up (fun p => share j p + (if j=i then 1 else 0)) :=
    amt_congr (fun t ht => share_lift (moved_sound h prop t ht) j)
  rw [e,amt_add]
  by_cases ji : j=i
  · simp only [if_pos ji]
    rw [← prop.exact_mass,mass]; ring
  · simp [ji,amount]

theorem run_share (hq : 0 < q) (v : Valid A n) (j : ℕ) (hj : j < n) :
    (A j).w ≤ amount (run q A n).labels (share j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let L := (run q A n).labels
    let a := allocate n (A n).r (A n).w L
    have g := v.shorten (Nat.le_succ n)
    have h : Legal q A n L := run_legal hq g
    have prop : Proper n (A n).r (A n).w L a :=
      allocate_spec n _ (v.nn n (by omega)) (run_pos q g)
    have rp : Pos (raised q n a) :=
      (pos_append ..).mpr ⟨prop.positive.1.act _,prop.positive.2⟩
    change (A j).w ≤ amount (act (clip q (A n).d n) (raised q n a)) (share j)
    rw [amt_act]
    refine le_trans ?_ (amt_le (f:=share j) rp
      (fun t ht => share_clip (raised_sound h prop t ht).1 j))
    rw [allocation h prop]
    by_cases e : j=n
    · subst j
      have e0 : amount L (share n) = 0 := by
        unfold amount
        apply List.sum_eq_zero
        intro b hb
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
        simp [(h _ hu).no_share (le_refl n)]
      simp [e0]
    · simp only [if_neg e,add_zero]; exact ih g (by omega)

end Charge
