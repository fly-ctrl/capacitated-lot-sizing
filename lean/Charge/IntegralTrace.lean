import Charge.Delayed

/-! The cost profiles are real, yet a rounded trace suffices on a physical
    integer grid. No restrictions on the linear rates or fees beyond Series. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Stream

def Integral (x : ℝ) := ∃ z : ℤ, x = (z : ℝ)

variable {x y q b : ℝ}

theorem int_zero : Integral 0 := ⟨0,by simp⟩

theorem Integral.add (hx : Integral x) (hy : Integral y) : Integral (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b, by push_cast; rfl⟩

theorem Integral.sub (hx : Integral x) (hy : Integral y) : Integral (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b, by push_cast; rfl⟩

theorem Integral.mul_nat (hx : Integral x) (j : ℕ) : Integral (j*x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨j*a, by push_cast; rfl⟩

theorem Integral.le_floor (hx : Integral x) (h : x ≤ y) : x ≤ (⌊y⌋:ℤ) := by
  obtain ⟨a,rfl⟩ := hx
  exact Int.cast_le.mpr (Int.le_floor.mpr h)

theorem floor_count (hq : 0 < q) (iq : Integral q) (ix : Integral x) (t : ℝ) :
    loss q ⌊t⌋ x = loss q t x := by
  refine le_antisymm ?_ (loss_mono hq (Int.floor_le t) x)
  rw [loss_le hq,← sub_le_iff_le_add]
  apply (ix.sub (iq.mul_nat _)).le_floor
  linarith [reached hq t x]

theorem floor_rest (hq : 0 < q) (iq : Integral q) (ix : Integral x) (t : ℝ) (m : ℕ) :
    rest q ⌊t⌋ m x = rest q t m x := by
  rw [rest,rest,pick,pick,floor_count hq iq ix]

theorem int_rest (iq : Integral q) (ix : Integral x) (t : ℝ) (m : ℕ) :
    Integral (rest q t m x) := by
  rw [rest,max_def]
  split
  · exact ix.sub (iq.mul_nat _)
  · exact int_zero

def roundCut (d : Decision) : Decision := {d with t := ⌊d.t⌋}

theorem rounded (hq : 0 < q) (iq : Integral q) (ib : Integral b)
    (L : List Decision) (hd : ∀ i ∈ L, Integral i.d) :
    unwind q (L.map roundCut) b = unwind q L b ∧ ∀ x ∈ unwind q L b, Integral x := by
  induction L generalizing b with
  | nil => simp [unwind]
  | cons i L ih =>
    have ix := (hd i (by simp)).add ib
    have ir := int_rest iq ix i.t i.m
    obtain ⟨he,hx⟩ := ih ir fun j hj => hd j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons,unwind,roundCut]
    rw [floor_rest hq iq ix,he]
    refine ⟨rfl,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl|ht
    · exact ix.sub ir
    exact hx x ht

variable {A : Series} {n : ℕ}

theorem trace_grid (hd : ∀ i < n, Integral (A.d i)) :
    ∀ i ∈ (run A q n).trace, Integral i.d := by
  induction n with
  | zero => simp [run,initial]
  | succ n ih =>
    simp only [run,append,List.mem_cons]
    intro i hi
    rcases hi with rfl|h
    · exact hd n (Nat.lt_succ_self _)
    exact ih (fun j hj => hd j (by omega)) i h

theorem integer_optimum (hq : 0 < q) (iq : Integral q)
    (hd : ∀ i < n, Integral (A.d i)) (h : A.live q n) :
    let s := run A q n
    let xs := unwind q (s.trace.map roundCut) 0
    A.Plan q n 0 xs s.frame.base ∧ (∀ v ∈ xs, Integral v) ∧
      ∀ L c, A.Plan q n 0 L c → s.frame.base ≤ c := by
  dsimp only
  obtain ⟨he,hi⟩ := rounded hq iq int_zero _ (trace_grid hd)
  rw [he]
  exact ⟨(optimal hq h le_rfl).1,hi,(optimal hq h le_rfl).2⟩

end Charge.WW.Stream
