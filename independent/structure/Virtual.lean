import Std

/-!
  Virtual occupancy for compacted binary subtrees.
  The executable trees in this file are the conceptual, uncontracted trees.
  Occupied positions are counted even along unary chains. The function
  cells counts how many records remain when every unary node is omitted.
-/
namespace EqualCharge.Virtual
set_option autoImplicit false

inductive Trie
  | empty
  | leaf
  | fork (l r : Trie)
  deriving Repr, DecidableEq

open Trie

def occ : Trie → Nat
  | .empty => 0
  | .leaf => 1
  | .fork a b => occ a + occ b + 1

def leaves : Trie → Nat
  | .empty => 0
  | .leaf => 1
  | .fork a b => leaves a + leaves b

def height : Trie → Nat
  | .empty => 0
  | .leaf => 0
  | .fork a b => max (height a) (height b) + 1

def cells : Trie → Nat
  | .empty => 0
  | .leaf => 1
  | .fork a b => cells a + cells b + (if a = empty ∨ b = empty then 0 else 1)

def Normal : Trie → Prop
  | .empty => True
  | .leaf => True
  | .fork a b => Normal a ∧ Normal b ∧ (a ≠ empty ∨ b ≠ empty)

def node (a b : Trie) := if a = empty ∧ b = empty then empty else fork a b

theorem compact (t : Trie) (ok : Normal t) :
    cells t + (if t = empty then 0 else 1) = 2 * leaves t := by
  induction t with
  | empty => decide
  | leaf => decide
  | fork a b ai bi =>
    rw [Normal] at ok
    have aeq := ai ok.1
    have beq := bi ok.2.1
    simp only [cells, leaves, reduceCtorEq, ite_false]
    split at aeq <;> split at beq <;> split
    all_goals first | omega | grind

theorem norm_node (a b : Trie) (ha : Normal a) (hb : Normal b) :
    Normal (node a b) := by
  unfold node
  split
  · exact True.intro
  · rw [Normal]
    exact ⟨ha,hb,by grind⟩

theorem bounds (a b : Trie) :
    occ a + occ b ≤ occ (node a b) ∧ occ (node a b) ≤ occ a + occ b + 1 := by
  unfold node
  split
  · next e => rw [e.1,e.2]; decide
  · simp [occ]

def Compatible : Trie → Trie → Prop
  | .empty, _ => True
  | _, .empty => True
  | .leaf, .leaf => True
  | .fork a b, .fork c d => Compatible a c ∧ Compatible b d
  | _, _ => False

def meld : Trie → Trie → Trie
  | .empty, t => t
  | t, .empty => t
  | .fork a b, .fork c d => .fork (meld a c) (meld b d)
  | _, _ => .leaf

def visits : Trie → Trie → Nat
  | .empty, _ => 0
  | _, .empty => 0
  | .fork a b, .fork c d => visits a c + visits b d + 1
  | _, _ => 1

def calls : Trie → Trie → Nat
  | .fork a b, .fork c d => calls a c + calls b d + 1
  | _, _ => 1

theorem accounts (s t : Trie) (fit : Compatible s t) :
    visits s t + occ (meld s t) = occ s + occ t ∧
    calls s t ≤ 2 * visits s t + 1 := by
  induction s generalizing t with
  | empty => cases t <;> simp [calls, visits, occ, meld]
  | leaf => cases t <;> simp_all [Compatible, calls, visits, occ, meld]
  | fork a b left right =>
    cases t with
    | empty => simp [calls, visits, occ, meld]
    | leaf => simp [Compatible] at fit
    | fork c d =>
      rw [Compatible] at fit
      have al := left c fit.1
      have br := right d fit.2
      simp only [calls, visits, occ, meld]
      omega

theorem member_left (s t : Trie) (hne : s ≠ empty) : meld s t ≠ empty := by
  cases s <;> cases t <;> simp_all [meld]

theorem norm_meld (s t : Trie) (good : Normal s) (valid : Normal t) :
    Normal (meld s t) := by
  induction s generalizing t with
  | empty => simpa [meld]
  | leaf => cases t <;> simp [meld,Normal]
  | fork a b left right =>
    cases t with
    | empty => simpa [meld]
    | leaf => simp [meld,Normal]
    | fork c d =>
      rw [Normal] at good valid
      rw [meld, Normal]
      refine ⟨left c good.1 valid.1, right d good.2.1 valid.2.1,?_⟩
      rcases good.2.2 with h|h
      · exact .inl (member_left _ _ h)
      · exact .inr (member_left _ _ h)


@[simp] theorem right_empty (a : Trie) : meld a empty = a := by cases a <;> rfl

@[simp] theorem left_empty (a : Trie) : meld empty a = a := by cases a <;> rfl

@[simp] theorem right_valid (a : Trie) : Compatible a empty := by cases a <;> exact True.intro

@[simp] theorem left_valid (a : Trie) : Compatible empty a := by cases a <;> exact True.intro

@[simp] theorem none_iff (a b : Trie) : meld a b = empty ↔ a = empty ∧ b = empty := by
  cases a <;> cases b <;> simp [meld]

theorem combine (a b c d : Trie) :
    meld (node a b) (node c d) = node (meld a c) (meld b d) := by
  unfold node
  simp only [none_iff]
  by_cases h : a = empty ∧ b = empty
  · simp [h.1, h.2]
  by_cases k : c = empty ∧ d = empty
  · simp [k.1, k.2]
  have q : ¬((a = empty ∧ c = empty) ∧ (b = empty ∧ d = empty)) := by grind
  rw [if_neg h, if_neg k, if_neg q, meld]

theorem fit_node {a b c d : Trie} (f : Compatible a c) (g : Compatible b d) :
    Compatible (node a b) (node c d) := by
  unfold node
  split <;> split <;> simp [Compatible, f, g]

def cut : Trie → List Bool → Trie × Trie
  | .empty, _ => (.empty, .empty)
  | .leaf, path => if path.headD true then (.leaf,.empty) else (.empty,.leaf)
  | .fork l r, path =>
    if path.headD false then
      let (x,y) := cut r path.tail
      (node l x, node empty y)
    else
      let (x,y) := cut l path.tail
      (node x empty, node y r)

theorem cut_ok (s : Trie) (p : List Bool) (hs : Normal s) :
    Normal (cut s p).1 ∧ Normal (cut s p).2 ∧
    Compatible (cut s p).1 (cut s p).2 ∧ meld (cut s p).1 (cut s p).2 = s ∧
    occ (cut s p).1 + occ (cut s p).2 ≤ occ s + height s := by
  induction s generalizing p with
  | empty => simp [cut, Normal, occ, height]
  | leaf => rw [cut]; split <;> simp [Normal, occ, height]
  | fork l r left right =>
    rw [Normal] at hs
    have top : node l r = fork l r := by unfold node; split <;> grind
    rw [cut]
    split
    · obtain ⟨a,b,c,d,e⟩ := right p.tail hs.2.1
      dsimp only
      refine ⟨norm_node _ _ hs.1 a, norm_node _ _ True.intro b, fit_node (right_valid _) c, ?_, ?_⟩
      · rw [combine,right_empty,d,top]
      · have h1 := (bounds l (cut r p.tail).1).2
        have h2 := (bounds empty (cut r p.tail).2).2
        rw [occ] at h2
        rw [occ,height]
        omega
    · obtain ⟨a,b,c,d,e⟩ := left p.tail hs.1
      dsimp only
      refine ⟨norm_node _ _ a True.intro, norm_node _ _ b hs.2.1, fit_node c (left_valid _), ?_, ?_⟩
      · rw [combine,left_empty,d,top]
      · have h1 := (bounds (cut l p.tail).1 empty).2
        have h2 := (bounds (cut l p.tail).2 r).2
        rw [occ] at h1
        rw [occ,height]
        omega

theorem leaves_positive (t : Trie) (a : Normal t) (n : t ≠ empty) : 0 < leaves t := by
  have h := compact t a
  rw [if_neg n] at h
  omega

/-- One dictionary can gain at most two virtual nodes after a single rotation. -/
theorem rotate_single (a b c : Trie) (na : Normal a) (nb : Normal b) (nc : Normal c) :
    occ (node a (node b c)) ≤ occ (node (node a b) c) + 2 * (leaves a + leaves b + leaves c) := by
  have h1 := (bounds a (node b c)).2
  have h2 := (bounds b c).2
  have h3 := (bounds (node a b) c).1
  have h4 := (bounds a b).1
  by_cases clean : a = empty ∧ b = empty ∧ c = empty
  · rw [clean.1,clean.2.1,clean.2.2]
    decide
  have t : 0 < leaves a + leaves b + leaves c := by
    by_cases x : a = empty
    · by_cases y : b = empty
      · have h := leaves_positive c nc (by grind)
        omega
      · have h := leaves_positive b nb y
        omega
    · have h := leaves_positive a na x
      omega
  omega

/-- The analogous bound for a double rotation, per dictionary. -/
theorem rotate_double (a p q b : Trie) (na : Normal a) (np : Normal p)
    (nq : Normal q) (nb : Normal b) :
    occ (node (node a p) (node q b)) ≤ occ (node (node a (node p q)) b)
      + 3 * (leaves a + leaves p + leaves q + leaves b) := by
  have h1 := (bounds (node a p) (node q b)).2
  have h2 := (bounds a p).2
  have h3 := (bounds q b).2
  have h4 := (bounds (node a (node p q)) b).1
  have h5 := (bounds a (node p q)).1
  have h6 := (bounds p q).1
  by_cases clean : a = empty ∧ p = empty ∧ q = empty ∧ b = empty
  · rw [clean.1,clean.2.1,clean.2.2.1,clean.2.2.2]
    decide
  have t : 0 < leaves a + leaves p + leaves q + leaves b := by
    by_cases x : a = empty
    · by_cases y : p = empty
      · by_cases z : q = empty
        · have h := leaves_positive b nb (by grind)
          omega
        · have h := leaves_positive q nq z
          omega
      · have h := leaves_positive p np y
        omega
    · have h := leaves_positive a na x
      omega
  omega

#print axioms compact
#print axioms accounts
#print axioms norm_meld
#print axioms cut_ok
#print axioms rotate_single
#print axioms rotate_double
end EqualCharge.Virtual

