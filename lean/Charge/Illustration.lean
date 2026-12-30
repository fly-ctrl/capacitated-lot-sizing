import Charge.FiniteRun

/-! The mixed atom-and-density illustration, derived from physical inputs. -/
set_option autoImplicit false
noncomputable section
namespace Charge.WW.Illustration

def data : Series where
  d i := if i = 2 then 5 else 0
  H i := if i = 0 then 5 else if i = 1 then 8 else 4
  f i := if i = 0 then 1 else if i = 1 then 3 else 7/2
  p _ := 0
  h i := if i = 1 then 1 else 0
  m i := if i = 0 then 2 else 1
  demand := by intro i; split <;> norm_num
  bound := by intro i; split_ifs <;> norm_num
  fee := by intro i; split_ifs <;> norm_num
  ww := by intro i; split <;> norm_num

def one (x : ℝ) : ℝ := if x ≤ 0 then 0 else 1
def two (x : ℝ) : ℝ := if x ≤ 0 then 0 else if x ≤ 5 then 1 else 3
def profile (x : ℝ) := two x + min 4 (max 0 x)

theorem fzero (P : Mass) (h : ∀ x, x ≤ 0 → P x = 0) (x : ℝ) :
    folded 4 0 P x = P x := by
  have h0 : width 4 0 = 1 := by
    rw [width,(loss_zero (by norm_num : (0:ℝ)<4) _ _).mpr le_rfl]
  simp only [folded,h0,zero_add,debit,add_zero,h 0 le_rfl,sub_zero]
  rcases le_total x 0 with hx|hx
  · simp [max_eq_left hx,h x hx,h 0 le_rfl]
  simp [max_eq_right hx]

theorem first : data.state 4 1 = ⟨5,0,one⟩ := by
  have e : offer 4 0 1 2 (fun _ => 0) = one := by
    funext x
    norm_num [offer,one]
  rw [Series.state,Series.state,Frame.advance]
  dsimp [data]
  rw [e]
  have z := (loss_zero (by norm_num : (0:ℝ)<4) 0 0).mpr le_rfl
  norm_num [width,z,debit]
  refine ⟨by norm_num [one,two],?_⟩
  funext x
  rw [inject]
  rw [fzero one (fun _ hy => if_pos hy)]
  simp only [one,zero_mul,add_zero,min_def]
  split_ifs <;> first | rfl | linarith

theorem second : data.state 4 2 = ⟨8,0,profile⟩ := by
  have e : offer 4 5 3 1 one = two := by
    funext x
    simp only [offer,one,two]
    split_ifs <;> norm_num <;> linarith
  rw [Series.state,first,Frame.advance]
  dsimp [data]
  rw [e]
  have z := (loss_zero (by norm_num : (0:ℝ)<4) 0 0).mpr le_rfl
  norm_num [width,z,debit]
  refine ⟨by norm_num [one,two],?_⟩
  funext x
  rw [inject]
  rw [fzero two (fun _ hy => if_pos hy)]
  simp only [profile,two,one_mul,min_def,max_def]
  split_ifs <;> first | rfl | linarith

theorem cutoff : (data.state 4 2).readCut (data.f 2) = 5/2 := by
  rw [second,Frame.readCut]
  apply IsGreatest.csSup_eq
  change IsGreatest {x | x ≤ 8 ∧ profile x ≤ 7/2} (5/2)
  refine ⟨?_,?_⟩
  · norm_num [profile,two]
  intro x hx
  change x ≤ 8 ∧ profile x ≤ 7/2 at hx
  simp only [profile,two,min_def,max_def] at hx
  split_ifs at hx <;> linarith

theorem trace : (Stream.run data 4 3).trace =
    [⟨5,5/2,1⟩,⟨0,5,1⟩,⟨0,0,2⟩] := by
  have tr (n : ℕ) :
      (Stream.run data 4 (n+1)).trace =
        ⟨data.d n,(data.state 4 n).readCut (data.f n),data.m n⟩ :: (Stream.run data 4 n).trace := by
    rw [Stream.run]
    dsimp only [Stream.append,Stream.row]
    rw [Stream.prepared,if_neg (show data.m n ≠ 0 by dsimp [data]; split <;> decide)]
  have c1 : (data.state 4 0).readCut (data.f 0) = 0 := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨le_rfl,by norm_num [Series.state,data]⟩,fun _ hx => hx.1⟩
  have c2 : (data.state 4 1).readCut (data.f 1) = 5 := by
    rw [first]
    apply IsGreatest.csSup_eq
    exact ⟨⟨le_rfl,by norm_num [one,data]⟩,fun _ hx => hx.1⟩
  rw [tr,tr,tr,cutoff,c1,c2]
  rfl

theorem live : data.live 4 3 := by
  intro i hi
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> norm_num [Series.reach,data]

theorem bill : (data.state 4 3).base = 11/2 := by
  have h : loss 4 0 5 = 2 := by
    have a := (loss_le (by norm_num : (0:ℝ)<4) 0 5 2).mpr (by norm_num)
    have b : ¬loss 4 0 5 ≤ 1 := by rw [loss_le (by norm_num)]; norm_num
    omega
  rw [Series.state,second,Frame.advance]
  norm_num [data,width,h,debit,offer,profile,two]

theorem result :
    let r := Finite.run data 4 3
    r.base = 11/2 ∧ Stream.unwind 4 r.trace 0 = [4,0,1] ∧
    data.Plan 4 3 0 [4,0,1] (11/2) ∧
    ∀ L c, data.Plan 4 3 0 L c → 11/2 ≤ c := by
  have hq : (0:ℝ) < 4 := by norm_num
  have eq := (Finite.simulate hq live).2.2
  have hb := (congrArg (fun s => s.frame.base) eq).trans ((Stream.base data 4 3).trans bill)
  have ht := (congrArg Stream.Raw.trace eq).trans trace
  change (Finite.run data 4 3).base = 11/2 at hb
  change (Finite.run data 4 3).trace = _ at ht
  have hx : Stream.unwind 4 (Finite.run data 4 3).trace 0 = [4,0,1] := by
    rw [ht]
    have unit (a x : ℝ) (h : a < x) (g : x ≤ a+4) : loss 4 a x = 1 := by
      have hi := (loss_le hq a x 1).mpr (by simpa)
      have lo := mt (loss_zero hq a x).mp h.not_ge
      omega
    have h1 := unit (5/2) 5 (by norm_num) (by norm_num)
    have h2 := (loss_zero hq 5 1).mpr (by norm_num)
    have h3 := unit 0 1 (by norm_num) (by norm_num)
    norm_num [Stream.unwind,rest,pick,h1,h2,h3]
  have hr := Finite.optimal hq live le_rfl
  dsimp only at hr
  rw [hx,hb] at hr
  exact ⟨hb,hx,hr⟩

end Charge.WW.Illustration
