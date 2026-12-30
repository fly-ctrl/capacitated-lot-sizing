import Std

/-!
  Amortized volume of the binary rotations used for the dynamic residue tree.
  Leaves carry no data here. A route is a list of branch choices ending at a
  leaf, with a default choice if the list is too short. The computation counts
  all leaves below the root of every single or double rotation. It does not
  count pointer implementation details or host allocation overhead.
-/
namespace EqualCharge.Rotation
set_option autoImplicit false

inductive Tree
  | leaf
  | fork (l r : Tree)
  deriving Repr

open Tree

def size : Tree → Nat
  | .leaf => 1
  | .fork l r => size l + size r

theorem positive (t : Tree) : 0 < size t := by
  induction t with
  | leaf => decide
  | fork l r hl hr => simp only [size]; omega

def height : Tree → Nat
  | .leaf => 0
  | .fork l r => max (height l) (height r) + 1

def Bal : Tree → Prop
  | .leaf => True
  | .fork l r => Bal l ∧ Bal r ∧ size l ≤ 4 * size r ∧ size r ≤ 4 * size l

def charge (x y : Nat) := 13 * max x y - 10 * (x + y)

def potential : Tree → Nat
  | .leaf => 0
  | .fork l r => potential l + potential r + charge (size l) (size r)

def branch (rev : Bool) (a b : Tree) : Tree :=
  if rev then fork b a else fork a b

def children (rev : Bool) : Tree → Tree × Tree
  | .leaf => (.leaf, .leaf)
  | .fork a b => if rev then (b, a) else (a, b)

theorem parts (rev : Bool) (t : Tree) (large : 1 < size t) :
    ∃ a b, t = branch rev a b := by
  cases t with
  | leaf => simp [size] at large
  | fork a b =>
    cases rev
    · exact ⟨a,b,rfl⟩
    · exact ⟨b,a,rfl⟩

@[simp] theorem children_branch (rev : Bool) (a b : Tree) :
    children rev (branch rev a b) = (a,b) := by cases rev <;> rfl

@[simp] theorem size_branch (rev : Bool) (a b : Tree) :
    size (branch rev a b) = size a + size b := by
  cases rev <;> simp [branch, size, Nat.add_comm]

@[simp] theorem potential_branch (rev : Bool) (a b : Tree) :
    potential (branch rev a b) = potential a + potential b + charge (size a) (size b) := by
  cases rev <;> simp [branch, potential, charge, Nat.add_comm, Nat.max_comm]

@[simp] theorem bal_branch (rev : Bool) (a b : Tree) :
    Bal (branch rev a b) ↔ Bal a ∧ Bal b ∧ size a ≤ 4*size b ∧ size b ≤ 4*size a := by
  cases rev <;> simp [branch, Bal, and_comm, and_left_comm]

def turn (rev : Bool) (a b : Tree) : Tree :=
  let (x,y) := children rev a
  if 2 * size y ≤ 5 * size b then branch rev x (branch rev y b)
  else
    let (p,q) := children rev y
    branch rev (branch rev x p) (branch rev q b)

theorem single {x y k : Nat}
    (count : x+y = 4*k+1) (h : x ≤ 4*y) (g : y ≤ 4*x) (c : 2*y ≤ 5*k) :
    y ≤ 4*k ∧ k ≤ 4*y ∧ x ≤ 4*(y+k) ∧ y+k ≤ 4*x ∧
      charge y k = 0 ∧ charge x (y+k) = 0 := by
  unfold charge
  omega

theorem double {x p q k : Nat}
    (count : x+(p+q) = 4*k+1) (h : x ≤ 4*(p+q)) (g : p+q ≤ 4*x)
    (hp : p ≤ 4*q) (hq : q ≤ 4*p) (c : 5*k < 2*(p+q)) (pos : 0 < k) :
    x ≤ 4*p ∧ p ≤ 4*x ∧ q ≤ 4*k ∧ k ≤ 4*q ∧ x+p ≤ 4*(q+k) ∧ q+k ≤ 4*(x+p) ∧
      charge x p = 0 ∧ charge q k = 0 ∧ charge (x+p) (q+k) = 0 := by
  unfold charge
  omega

theorem turn_ok (rev : Bool) (a b : Tree) (ha : Bal a) (hb : Bal b)
    (count : size a = 4 * size b + 1) :
    size (turn rev a b) = size a + size b ∧ Bal (turn rev a b) ∧
    potential (turn rev a b) ≤ potential a + potential b := by
  have bk := positive b
  obtain ⟨x,y,rfl⟩ := parts rev a (by omega)
  rw [bal_branch] at ha
  rw [size_branch] at count
  unfold turn
  simp only [children_branch]
  by_cases c : 2 * size y ≤ 5 * size b
  · rw [if_pos c]
    obtain ⟨a1,a2,a3,a4,d1,d2⟩ := single count ha.2.2.1 ha.2.2.2 c
    simp only [size_branch, bal_branch, potential_branch, d1, d2]
    exact ⟨by omega, ⟨ha.1, ⟨ha.2.1, hb, a1, a2⟩, a3, a4⟩, by omega⟩
  · rw [if_neg c]
    obtain ⟨p,q,rfl⟩ := parts rev y (by omega)
    rw [bal_branch] at ha
    simp only [size_branch] at ha count c
    obtain ⟨a1,a2,a3,a4,a5,a6,d1,d2,d3⟩ :=
      double count ha.2.2.1 ha.2.2.2 ha.2.1.2.2.1 ha.2.1.2.2.2 (by omega) bk
    simp only [children_branch, size_branch, bal_branch, potential_branch, d1, d2, d3]
    exact ⟨by omega, ⟨⟨ha.1,ha.2.1.1,a1,a2⟩, ⟨ha.2.1.2.1,hb,a3,a4⟩,a5,a6⟩, by omega⟩


structure Outcome where
  tree : Tree
  volume : Nat

def repair (l r : Tree) : Outcome :=
  if size l > 4*size r then ⟨turn false l r, size l + size r⟩
  else if size r > 4*size l then ⟨turn true r l, size l + size r⟩
  else ⟨.fork l r, 0⟩

theorem repair_ok (l r : Tree) (hl : Bal l) (hr : Bal r)
    (a : size l ≤ 4*size r+1) (b : size r ≤ 4*size l+1) :
    size (repair l r).tree = size l + size r ∧ Bal (repair l r).tree ∧
    2 * (repair l r).volume + 5 * potential (repair l r).tree ≤
      5 * (potential l + potential r + charge (size l) (size r)) := by
  unfold repair
  split
  · dsimp only
    obtain ⟨s,j,v⟩ := turn_ok false l r hl hr (by omega)
    refine ⟨s,j,?_⟩
    unfold charge
    omega
  · split
    · dsimp only
      obtain ⟨s,j,v⟩ := turn_ok true r l hr hl (by omega)
      refine ⟨by omega,j,?_⟩
      unfold charge
      omega
    · exact ⟨rfl, ⟨hl,hr,by omega,by omega⟩,by simp [potential]⟩

def after (cost : Nat) (a : Outcome) : Outcome := ⟨a.tree, a.volume + cost⟩

def insert : Tree → List Bool → Outcome
  | .leaf, _ => ⟨.fork .leaf .leaf, 0⟩
  | .fork l r, route =>
    if route.headD false then
      let x := insert r route.tail
      after x.volume (repair l x.tree)
    else
      let x := insert l route.tail
      after x.volume (repair x.tree r)

theorem insert_ok (t : Tree) (route : List Bool) (bal : Bal t) :
    size (insert t route).tree = size t + 1 ∧ Bal (insert t route).tree ∧
    2 * (insert t route).volume + 5 * potential (insert t route).tree ≤
      5 * potential t + 15 * height t := by
  induction t generalizing route with
  | leaf => simp [insert, size, Bal, potential, charge, height]
  | fork l r left right =>
    simp only [insert, after, size, potential, height]
    rw [Bal] at bal
    split
    · dsimp only
      obtain ⟨h,br,c⟩ := right route.tail bal.2.1
      obtain ⟨e,p,d⟩ := repair_ok l (insert r route.tail).tree bal.1 br (by omega) (by omega)
      refine ⟨by omega,p,?_⟩
      unfold charge at d ⊢
      omega
    · dsimp only
      obtain ⟨h,bl,c⟩ := left route.tail bal.1
      obtain ⟨e,p,d⟩ := repair_ok (insert l route.tail).tree r bl bal.2.1 (by omega) (by omega)
      refine ⟨by omega,p,?_⟩
      unfold charge at d ⊢
      omega


theorem grow {h a b : Nat} (prev : 5 ^ h ≤ 4 ^ h * a) (small : a ≤ 4 * b) :
    5 ^ (h+1) ≤ 4 ^ (h+1) * (a+b) := by
  have step : a * 5 ≤ 4 * (a+b) := by omega
  calc
    5 ^ (h+1) = 5 ^ h * 5 := Nat.pow_succ _ _
    _ ≤ 4 ^ h * a * 5 := Nat.mul_le_mul_right 5 prev
    _ = 4 ^ h * (a*5) := Nat.mul_assoc _ _ _
    _ ≤ 4 ^ h * (4 * (a+b)) := Nat.mul_le_mul_left _ step
    _ = 4 ^ (h+1) * (a+b) := by rw [Nat.pow_succ, Nat.mul_assoc]

theorem height_exp (t : Tree) (bal : Bal t) : 5 ^ height t ≤ 4 ^ height t * size t := by
  induction t with
  | leaf => decide
  | fork l r il ir =>
    rw [Bal] at bal
    rw [height,size]
    by_cases g : height l ≥ height r
    · rw [Nat.max_eq_left g]
      exact grow (il bal.1) bal.2.2.1
    · rw [Nat.max_eq_right (by omega), Nat.add_comm (size l)]
      exact grow (ir bal.2.1) bal.2.2.2

theorem dyadic : ∀ h : Nat, 4 ^ h * 2 ^ (h / 4) ≤ 5 ^ h
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | h+4 => by
    have g := Nat.mul_le_mul (dyadic h) (by decide : 4 ^ 4 * 2 ≤ 5 ^ 4)
    rw [Nat.pow_add, Nat.pow_add 5, show (h+4)/4 = h/4+1 by omega, Nat.pow_succ 2]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) g

theorem logarithmic (t : Tree) (bal : Bal t) :
    height t < 4 * ((size t).log2 + 1) := by
  have g := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (dyadic (height t)) (height_exp t bal)) (Nat.pow_pos (by decide))
  have e := (Nat.le_log2 (Nat.ne_of_gt (positive t))).mpr g
  omega

/-- Lists are newest first. One initial leaf represents the first birth. -/
def play : List (List Bool) → Outcome
  | [] => ⟨leaf,0⟩
  | route :: rest =>
    let before := play rest
    after before.volume (insert before.tree route)

theorem total (routes : List (List Bool)) :
    size (play routes).tree = routes.length + 1 ∧ Bal (play routes).tree ∧
    2 * (play routes).volume + 5 * potential (play routes).tree ≤
      60 * routes.length * ((routes.length+1).log2 + 1) := by
  induction routes with
  | nil => simp [play, size, Bal, potential]
  | cons route rest ih =>
    obtain ⟨s,b,w⟩ := ih
    obtain ⟨a,h,c⟩ := insert_ok _ route b
    simp only [play, after, List.length_cons]
    refine ⟨by omega,h,?_⟩
    have j := logarithmic _ b
    rw [s] at j
    have logstep : (rest.length+1).log2 ≤ (rest.length+1+1).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    have step := Nat.mul_le_mul_left (60 * rest.length) (Nat.add_le_add_right logstep 1)
    rw [Nat.mul_add 60 rest.length 1, Nat.add_mul, Nat.mul_one]
    omega

theorem bound (routes : List (List Bool)) :
    (play routes).volume ≤ 30 * routes.length * ((routes.length+1).log2 + 1) := by
  have e := (total routes).2.2
  have q : 60 * routes.length = 2 * (30 * routes.length) := by omega
  rw [q, Nat.mul_assoc] at e
  omega

#print axioms turn_ok
#print axioms repair_ok
#print axioms insert_ok
#print axioms logarithmic
#print axioms total
#print axioms bound
end EqualCharge.Rotation

