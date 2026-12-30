import Std

/-!
A perfect binary key universe. Nodes with empty subtrees or exactly one
nonempty child are not allocated in the compressed representation.
The virtual count uses all occupied prefixes, including unary ones.
-/
set_option autoImplicit false
namespace Charge.Trie

inductive Shape : Nat → Type where
  | tip : Bool → Shape 0
  | fork {d : Nat} : Shape d → Shape d → Shape (d+1)
open Shape

variable {d : Nat}

def vacant : (h : Nat) → Shape h
  | 0 => tip false
  | h+1 => fork (vacant h) (vacant h)

def leaves : {h : Nat} → Shape h → Nat
  | _,tip b => b.toNat
  | _,fork a b => leaves a + leaves b

def mark (t : Shape d) := if leaves t = 0 then 0 else 1

def virtual : {h : Nat} → Shape h → Nat
  | _,tip b => b.toNat
  | _,fork a b => virtual a + virtual b + mark (fork a b)

def storage : {h : Nat} → Shape h → Nat
  | _,tip b => b.toNat
  | _,fork a b => storage a + storage b + mark a * mark b

def meld : {h : Nat} → Shape h → Shape h → Shape h
  | _,tip a,tip b => tip (a || b)
  | _,fork a b,fork x y => fork (meld a x) (meld b y)

def work : {h : Nat} → Shape h → Shape h → Nat
  | _,tip _,tip _ => 1
  | _,fork a b,fork x y =>
    if mark (fork a b) * mark (fork x y) = 0 then 1
    else 1 + work a x + work b y

def overlap : {h : Nat} → Shape h → Shape h → Nat
  | _,tip a,tip b => a.toNat * b.toNat
  | _,fork a b,fork x y =>
    mark (fork a b) * mark (fork x y) + overlap a x + overlap b y

theorem empty_leaves (d : Nat) : leaves (vacant d) = 0 := by
  induction d <;> simp_all [vacant,leaves]

theorem empty_virtual (d : Nat) : virtual (vacant d) = 0 := by
  induction d <;> simp_all [vacant,virtual,mark,leaves,empty_leaves]

theorem storage_formula (t : Shape d) : storage t + mark t = 2 * leaves t := by
  induction t with
  | tip b => cases b <;> simp [mark,storage,leaves]
  | fork a b ih il =>
    simp only [storage,mark,leaves] at *
    by_cases x : leaves a = 0 <;> by_cases y : leaves b = 0 <;>
      simp [x,y,Nat.add_eq_zero_iff] at * <;> omega

theorem empty_meld (a b : Shape d) :
    leaves (meld a b) = 0 ↔ leaves a = 0 ∧ leaves b = 0 := by
  induction a with
  | tip x => cases b with
    | tip y => cases x <;> cases y <;> decide
  | fork l r ih ij =>
    cases b with
    | fork x y =>
      simp only [meld,leaves,Nat.add_eq_zero_iff,ih,ij]
      omega

theorem mark_meld (a b : Shape d) :
    mark (meld a b) + mark a * mark b = mark a + mark b := by
  by_cases x : leaves a = 0 <;> by_cases y : leaves b = 0 <;>
    simp [mark,empty_meld,x,y]

theorem exact_charge (a b : Shape d) :
    virtual (meld a b) + overlap a b = virtual a + virtual b := by
  induction a with
  | tip x => cases b with
    | tip y => cases x <;> cases y <;> decide
  | fork l r ih ij =>
    cases b with
    | fork x y =>
      have p := mark_meld (fork l r) (fork x y)
      simp only [meld,virtual,overlap] at p ⊢
      have := ih x
      have := ij y
      omega

theorem recursion (a b : Shape d) :
    work a b ≤ 2 * overlap a b + 1 := by
  induction a with
  | tip x => cases b with
    | tip y => cases x <;> cases y <;> decide
  | fork l r ih ij =>
    cases b with
    | fork x y =>
      simp only [work,overlap]
      split <;> have := ih x <;> have := ij y <;> omega

theorem meld_cost (a b : Shape d) :
    work a b + 2 * virtual (meld a b) ≤ 1 + 2 * (virtual a + virtual b) := by
  have := exact_charge a b
  have := recursion a b
  omega

theorem virtual_bound (a : Shape d) :
    virtual a ≤ (d+1)*leaves a := by
  induction a with
  | tip b => cases b <;> decide
  | @fork d l r ih ij =>
    rw [virtual,leaves, Nat.add_mul, Nat.mul_add, Nat.one_mul]
    simp only [mark,leaves]
    by_cases z : leaves l + leaves r = 0 <;> simp only [z,if_true,if_false] <;> omega


/-- A split follows just one path. At a leaf either side can receive it.
An actual partial mass split also inserts a singleton with a fresh ID. -/
inductive Slice : {h : Nat} → Shape h → Shape h → Shape h → Prop where
  | stopL {h} (a : Shape h) : Slice a a (vacant h)
  | stopR {h} (a : Shape h) : Slice a (vacant h) a
  | goL {h} {a l r : Shape h} (b : Shape h) (p : Slice a l r) :
    Slice (fork a b) (fork l (vacant h)) (fork r b)
  | goR {h} {b l r : Shape h} (a : Shape h) (p : Slice b l r) :
    Slice (fork a b) (fork a l) (fork (vacant h) r)

theorem slice_count {a l r : Shape d} (p : Slice a l r) :
    leaves l + leaves r = leaves a := by
  induction p <;> simp only [leaves,empty_leaves] <;> omega

theorem mark_slice {a l r : Shape d} (p : Slice a l r) :
    mark l + mark r ≤ mark a + 1 := by
  have e := slice_count p
  by_cases x : leaves l = 0 <;> by_cases y : leaves r = 0 <;>
    simp [mark,x,y,← e] <;> omega

theorem slice_charge {a l r : Shape d} (p : Slice a l r) :
    virtual l + virtual r ≤ virtual a + d + 1 := by
  induction p with
  | stopL | stopR => rw [empty_virtual]; omega
  | goL b p ih =>
    have := mark_slice (Slice.goL b p)
    simp only [virtual,empty_virtual]
    omega
  | goR a p ih =>
    have := mark_slice (Slice.goR a p)
    simp only [virtual,empty_virtual]
    omega

abbrev Forest (d : Nat) := List (Shape d)
def phi (L : Forest d) := (L.map virtual).sum
def cells (L : Forest d) := (L.map storage).sum
def count (L : Forest d) := (L.map leaves).sum

theorem linear_cells (L : Forest d) : cells L ≤ 2*count L := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have h := storage_formula a
    simp only [cells,count,List.map_cons,List.sum_cons] at *
    omega

/-- The first index is the number of primitive dictionary operations,
the second is their model cost (a unit per visited virtual call for meld,
one path budget per insertion or split). Never charge for a virtual tree
allocation. Destruction and outer-row operations are separate. -/
inductive Edit : Forest d → Forest d → Nat → Nat → Prop where
  | join (a b : Shape d) (tail : Forest d) :
    Edit (a::b::tail) (meld a b::tail) 1 (work a b)
  | split {a l r : Shape d} (tail : Forest d) (h : Slice a l r) :
    Edit (a::tail) (l::r::tail) 1 (d+1)
  | birth (a : Shape d) (tail : Forest d) (h : leaves a = 1) :
    Edit tail (a::tail) 1 (d+1)
  | expire (a : Shape d) (tail : Forest d) : Edit (a::tail) tail 1 1
  | perm {a b : Forest d} (h : a.Perm b) : Edit a b 0 0
  | trans {a b c : Forest d} {n m i j : Nat} (p : Edit a b n i) (q : Edit b c m j) :
    Edit a c (n+m) (i+j)

theorem perm_total {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem amortized {L M : Forest d} {n k : Nat} (p : Edit L M n k) :
    k + 2*phi M ≤ (3*(d+1))*n + 2*phi L := by
  induction p with
  | join a b t =>
    have h := meld_cost a b
    simp only [phi,List.map_cons,List.sum_cons,Nat.mul_one]
    omega
  | split t p =>
    have h := slice_charge p
    simp only [phi,List.map_cons,List.sum_cons,Nat.mul_one]
    omega
  | birth a t s =>
    have h := virtual_bound a
    rw [s,Nat.mul_one] at h
    simp only [phi,List.map_cons,List.sum_cons,Nat.mul_one]
    omega
  | expire a t =>
    simp only [phi,List.map_cons,List.sum_cons,Nat.mul_one]
    omega
  | perm h =>
    simp only [phi,perm_total (h.map virtual),Nat.mul_zero,Nat.zero_add]
    exact Nat.le_refl _
  | trans p q a b => rw [Nat.mul_add]; omega

theorem from_empty {L : Forest d} {n k : Nat} (p : Edit [] L n k) :
    k ≤ (3*(d+1))*n := by
  have h := amortized p
  rw [show phi ([] : Forest d) = 0 from rfl] at h
  omega

end Charge.Trie
