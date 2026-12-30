import Charge.Point

/-! Finite labelled measures. Equal positions need not have equal histories. -/
set_option autoImplicit false
noncomputable section
namespace Charge

structure Token where
  p : Site
  z : ℝ

abbrev Bag := List Token
def Pos (L : Bag) := ∀ t ∈ L, 0 < t.z
def amount (L : Bag) (f : Site → ℝ) : ℝ := (L.map fun t => t.z * f t.p).sum
def mass (L : Bag) := amount L (fun _ => 1)
def act (f : Site → Site) (L : Bag) : Bag := L.map fun t => {t with p := f t.p}

variable {L M : Bag} {f g : Site → ℝ}

@[simp] theorem amt_nil (f : Site → ℝ) : amount [] f = 0 := rfl
@[simp] theorem amt_cons (t : Token) (L : Bag) (f : Site → ℝ) :
    amount (t::L) f = t.z * f t.p + amount L f := by simp [amount]
@[simp] theorem amt_append (L M : Bag) (f : Site → ℝ) :
    amount (L++M) f = amount L f + amount M f := by simp [amount]
@[simp] theorem amt_act (L : Bag) (F : Site → Site) (g : Site → ℝ) :
    amount (act F L) g = amount L (fun p => g (F p)) := by simp [amount,act,Function.comp_def]
theorem amt_add (L : Bag) (f g : Site → ℝ) :
    amount L (fun p => f p + g p) = amount L f + amount L g := by
  simp only [amount,mul_add,List.sum_map_add]
theorem amt_perm (h : L.Perm M) (f : Site → ℝ) : amount L f = amount M f :=
  (h.map _).sum_eq
theorem amt_congr (h : ∀ t ∈ L, f t.p = g t.p) : amount L f = amount L g := by
  unfold amount
  congr 1
  exact List.map_congr_left fun t ht => congrArg (t.z * ·) (h t ht)
theorem amt_le (hp : Pos L) (h : ∀ t ∈ L, f t.p ≤ g t.p) : amount L f ≤ amount L g :=
  List.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t ht) (hp t ht).le
theorem amt_pos (hp : Pos L) (h : ∀ t ∈ L, 0 ≤ f t.p) : 0 ≤ amount L f := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  exact mul_nonneg (hp t ht).le (h t ht)

@[simp] theorem pos_cons (t : Token) (L : Bag) :
    Pos (t::L) ↔ 0 < t.z ∧ Pos L := by simp [Pos]
@[simp] theorem pos_nil : Pos [] := by simp [Pos]
@[simp] theorem pos_append (L M : Bag) : Pos (L++M) ↔ Pos L ∧ Pos M := by
  simp only [Pos,List.mem_append,or_imp,forall_and]
theorem Pos.act (hp : Pos L) (F : Site → Site) : Pos (Charge.act F L) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  exact hp a ha

def descending (L : Bag) : Bag := L.mergeSort (fun s t => decide (t.p.y ≤ s.p.y))
def Ordered (L : Bag) := L.Pairwise (fun s t => t.p.y ≤ s.p.y)

theorem sorting (L : Bag) : Ordered (descending L) ∧ (descending L).Perm L := by
  have h := List.pairwise_mergeSort (le:=fun s t : Token => decide (t.p.y ≤ s.p.y))
    (by intro a b c; simp; exact fun ba cb => cb.trans ba)
    (by intro a b; simp; exact le_total _ _) L
  exact ⟨by simpa [Ordered,descending] using h,List.mergeSort_perm _ _⟩

structure Deal where
  up : Bag
  stay : Bag

/-- Process a sorted list down to r. Older records stay in the list as
    inert terminal records. At most one positive atom is created. -/
def split (i : ℕ) (r v : ℝ) : Bag → Deal
  | [] => if 0 < v then ⟨[⟨seed i r,v⟩],[]⟩ else ⟨[],[]⟩
  | t::ts =>
      if v ≤ 0 then ⟨[], t::ts⟩
      else if t.p.y ≤ r then ⟨[⟨seed i r,v⟩], t::ts⟩
      else if v < t.z then
        ⟨[⟨t.p,v⟩], ⟨t.p,t.z-v⟩::ts⟩
      else
        let a := split i r (v-t.z) ts
        ⟨t::a.up, a.stay⟩

structure Proper (i : ℕ) (r v : ℝ) (L : Bag) (a : Deal) : Prop where
  positive : Pos a.up ∧ Pos a.stay
  exact_mass : mass a.up = v
  account : ∀ f, f (seed i r) = 0 → amount L f = amount a.up f + amount a.stay f
  start : ∀ t ∈ a.up, r ≤ t.p.y
  between : ∀ s ∈ a.stay, ∀ t ∈ a.up, s.p.y ≤ t.p.y
  fromUp : ∀ t ∈ a.up, t.p = seed i r ∨ ∃ u ∈ L, t.p = u.p
  fromStay : ∀ t ∈ a.stay, ∃ u ∈ L, t.p = u.p
  size : a.up.length + a.stay.length ≤ L.length + 1


theorem proper_idle (i : ℕ) (r : ℝ) (p : Pos L) : Proper i r 0 L ⟨[],L⟩ := by
  refine ⟨by simp [p], by simp [mass], by simp, by simp, by simp, by simp, ?_, by simp⟩
  exact fun t ht => ⟨t,ht,rfl⟩

theorem proper_seed (i : ℕ) {r v : ℝ} (hv : 0 < v) (p : Pos L)
    (h : ∀ t ∈ L, t.p.y ≤ r) : Proper i r v L ⟨[⟨seed i r,v⟩],L⟩ := by
  refine ⟨by simp [p,hv], by simp [mass], ?_, by simp [seed], ?_, ?_, ?_, by simp [add_comm]⟩
  · intro f hf; simp [hf]
  · simpa [seed] using h
  · simp
  · exact fun t ht => ⟨t,ht,rfl⟩

theorem proper_cut (i : ℕ) {r v : ℝ} {t : Token} (hv : 0 < v) (h : v < t.z)
    (fit : r ≤ t.p.y) (p : Pos L) (hi : ∀ u ∈ L, u.p.y ≤ t.p.y) :
    Proper i r v (t::L) ⟨[⟨t.p,v⟩],⟨t.p,t.z-v⟩::L⟩ := by
  refine ⟨by simp [p,hv,h], by simp [mass], ?_, by simp [fit], ?_, ?_, ?_, by simp [add_comm]⟩
  · intro f _; simp; ring
  · simpa using hi
  · intro u hu
    obtain rfl := List.mem_singleton.mp hu
    exact Or.inr ⟨t,List.mem_cons_self,rfl⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨t,List.mem_cons_self,rfl⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,rfl⟩

theorem Proper.more {i : ℕ} {r v : ℝ} {t : Token} {a : Deal}
    (prop : Proper i r (v-t.z) L a) (p : 0 < t.z) (fit : r ≤ t.p.y)
    (hi : ∀ u ∈ L, u.p.y ≤ t.p.y) :
    Proper i r v (t::L) ⟨t::a.up,a.stay⟩ := by
  refine ⟨⟨(pos_cons ..).mpr ⟨p,prop.positive.1⟩,prop.positive.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have x := prop.exact_mass
    simp only [mass,amt_cons,mul_one] at *
    linarith
  · intro f hf
    simp only [amt_cons,prop.account f hf,add_assoc]
  · exact fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ fit) (prop.start u)
  · intro s hs u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · obtain ⟨b,hb,hp⟩ := prop.fromStay s hs
      rw [hp]; exact hi b hb
    exact prop.between s hs u hu
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact Or.inr ⟨u,List.mem_cons_self,rfl⟩
    rcases prop.fromUp u hu with e|⟨s,hs,e⟩
    · exact Or.inl e
    exact Or.inr ⟨s,List.mem_cons_of_mem _ hs,e⟩
  · intro u hu
    obtain ⟨s,hs,e⟩ := prop.fromStay u hu
    exact ⟨s,List.mem_cons_of_mem _ hs,e⟩
  · have := prop.size
    simp only [List.length_cons]
    omega

theorem split_spec (i : ℕ) {r v : ℝ} (hv : 0 ≤ v) (p : Pos L) (o : Ordered L) :
    Proper i r v L (split i r v L) := by
  induction L generalizing v with
  | nil =>
    rw [split]
    split
    · exact proper_seed i (by assumption) p (by simp)
    · have : v = 0 := by linarith
      subst v; exact proper_idle i _ p
  | cons t ts ih =>
    rw [split]
    obtain ⟨hi,ot⟩ := List.pairwise_cons.mp o
    obtain ⟨pt,ps⟩ := (pos_cons ..).mp p
    split
    · have : v = 0 := by linarith
      subst v; exact proper_idle i _ p
    rename_i nv
    split
    · rename_i le
      apply proper_seed i (by linarith) p
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · assumption
      exact (hi u hu).trans le
    rename_i late
    split
    · exact proper_cut i (by linarith) (by assumption) (by linarith) ps hi
    · exact (ih (v:=v-t.z) (by linarith) ps ot).more pt (by linarith) hi

def allocate (i : ℕ) (r v : ℝ) (L : Bag) := split i r v (descending L)

theorem allocate_spec (i : ℕ) (r : ℝ) {v : ℝ} (hv : 0 ≤ v) (p : Pos L) :
    Proper i r v L (allocate i r v L) := by
  obtain ⟨o,perm⟩ := sorting L
  have h : Pos (descending L) := fun t ht => p t (perm.mem_iff.mp ht)
  have a := split_spec (r:=r) i hv h o
  refine ⟨a.positive,a.exact_mass,?_,a.start,a.between,?_,?_,?_⟩
  · intro f hf; exact (amt_perm perm f).symm.trans (a.account f hf)
  · intro t ht
    rcases a.fromUp t ht with e|⟨s,hs,e⟩
    · exact Or.inl e
    exact Or.inr ⟨s,perm.mem_iff.mp hs,e⟩
  · intro t ht
    obtain ⟨s,hs,e⟩ := a.fromStay t ht
    exact ⟨s,perm.mem_iff.mp hs,e⟩
  · simpa only [allocate,perm.length_eq] using a.size

end Charge
