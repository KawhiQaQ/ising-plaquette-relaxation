import PlaquetteGap.Detectability
import PlaquetteGap.Average
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

/-- 1 minus the square of the centered one-sweep singular norm (the paper's g). -/
def checkerboardGap (J : Couplings m) (K : ℝ) :=
  let p := gibbs J K
  sInf {d : ℝ | ∃ f : SpinState m → ℝ, expect p f=0 ∧ pair p f f=1 ∧
    1-pair p (sweep J K f) (sweep J K f)=d}

theorem detectability (J : Couplings m) (K : ℝ) (f : SpinState m → ℝ) :
    let p := gibbs J K
    let y := sweep J K f
    siteForm J K y ≤ 16*(pair p f f-pair p y y) := by
  let p := gibbs J K
  let hp := gibbs_pos J K
  let v := refreshMap p (colorKey true) f
  let B := refreshMap p (colorKey false)
  let R := fun i => refreshMap p (siteKey i)
  let N := weightedNorm p hp
  let s := univ.filter (fun i : Site m => color i=false)
  obtain ⟨z,a,ha,_,hz,hB,hE,hr⟩ := layer_losses J K false v s (fun i hi => (mem_filter.mp hi).2)
  have zB : B z=z := fixed_color p z hp false (fun i hi => hz i (by simp [s,hi]))
  have zy : z=sweep J K f := zB.symm.trans hB
  have bound (i : Site m) : N (z-R i z) ≤ ∑ j ∈ neighborhood i,a j := by
    cases h : color i with
    | false =>
      have hh := hz i (by simp [s,h])
      change R i z=z at hh
      rw [hh,sub_self]
      exact (show N 0=0 by simp [N,weightedNorm]).le.trans (sum_nonneg fun j _ => ha j)
    | true =>
      apply hr
      have hh := site_fixes_color p f hp i
      rw [h] at hh; exact hh
  let C := fun i j : Site m => if j ∈ neighborhood i then (1:ℝ) else 0
  have row (i : Site m) : (∑ j,C i j) ≤ 4 := by
    have h : (∑ j,C i j)=(neighborhood i).card := by simp [C]
    rw [h]; exact_mod_cast neigh_card i
  have col (j : Site m) : (∑ i,C i j) ≤ 4 := by
    have eqn (i : Site m) : C i j=C j i := by by_cases h : j ∈ neighborhood i <;> have h' := neigh_symm i j <;> simp_all [C]
    simpa only [eqn] using row j
  have sch := spatial_schur C a 4 (fun i j => by dsimp [C]; split <;> norm_num)
    (by norm_num) row col
  have ha' (i : Site m) : (∑ j,C i j*a j) = ∑ j ∈ neighborhood i,a j := by
    simp [C,ite_mul,← sum_filter]
  simp_rw [ha'] at sch
  have he (i : Site m) : energy p (siteKey i) z ≤ (∑ j ∈ neighborhood i,a j)^2 := by
    rw [energy_pair,← weighted_square p _ hp]
    exact (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun j _ => ha j)).2 (bound i)
  have sumz := (sum_le_sum (s := univ) fun i _ => he i).trans sch
  change N z^2+(∑ j,(a j)^2)=N v^2 at hE
  have hv := projection_loss p f hp (colorKey true)
  have hpz := energy_nonneg p f (fun x => (hp x).le) (colorKey (m := m) true)
  have hv' : pair p v v ≤ pair p f f := by linarith
  change siteForm J K (sweep J K f) ≤ 16*(pair p f f-pair p (sweep J K f) (sweep J K f))
  rw [← zy]
  change (∑ i,energy p (siteKey i) z) ≤ _
  change (weightedNorm p hp z)^2+_=(weightedNorm p hp v)^2 at hE
  rw [weighted_square,weighted_square] at hE
  linarith only [hE,sumz,hv']

theorem sweep_gap_bounds (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w)<1) :
    ((1-4*Real.tanh (2*w))*Real.exp (-16*w)/(17*1024))*Real.exp (-(activation J K)) ≤ checkerboardGap J K ∧
    checkerboardGap J K ≤ (64*Real.exp (16*w))*Real.exp (-(activation J K)) := by
  let p := gibbs J K
  let hp := gibbs_pos J K
  let E := {d : ℝ | ∃ f : SpinState m → ℝ,expect p f=0 ∧ pair p f f=1 ∧ 1-pair p (sweep J K f) (sweep J K f)=d}
  let d := (1-4*Real.tanh (2*w))*tileRate w K (hasEven J)
  have ht : 0 ≤ Real.tanh (2*w) := by
    rw [← exp_ratio_constant]; exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hact : 0 ≤ activation J K := by unfold activation; split <;> linarith
  have d1 : d ≤ 1 := by
    have e₁ : Real.exp (-16*w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e₂ := Real.one_le_exp hact
    have scale₀ : 0 < 1024*Real.exp (activation J K) := by positivity
    change (1-4*Real.tanh (2*w))*(Real.exp (-16*w)*(1024*Real.exp (activation J K))⁻¹) ≤ 1
    rw [← mul_assoc,← div_eq_mul_inv,div_le_one scale₀]
    nlinarith only [e₁,e₂,mul_nonneg ht (Real.exp_pos (-16*w)).le]
  have expr : d/17 = ((1-4*Real.tanh (2*w))*Real.exp (-16*w)/(17*1024))*Real.exp (-(activation J K)) := by
    dsimp [d,tileRate,activation]; rw [Real.exp_neg]; ring
  have mem (i : Tile m) : energy p (colorKey false) (observable i (false,false)) ∈ E := by
    let h := observable i (false,false)
    have keep : refreshMap p (colorKey true) h=h := keeps_spin p hp i (false,false)
    have sw : sweep J K h=refreshMap p (colorKey false) h := congrArg (refreshMap p (colorKey false)) keep
    refine ⟨h,spin_expectation J K i _,spin_unit J K i _,?_⟩
    rw [sw]
    have z := projection_loss p h hp (colorKey false)
    rw [spin_unit J K i (false,false)] at z
    linarith
  have lower : d/17 ∈ lowerBounds E := by
    rintro e ⟨f,h0,h1,rfl⟩
    let y := sweep J K f
    have centered : expect p y=0 :=
      ((mean_refresh p _ hp (colorKey false)).trans (mean_refresh p _ hp (colorKey true))).trans h0
    have h := continuous_form_lower J K w hK hw hn hr y centered
    change d*pair p y y ≤ _ at h
    have dl := detectability J K f
    change siteForm J K y ≤ 16*(pair p f f-pair p y y) at dl
    rw [h1] at dl
    have non := sum_nonneg (s := univ) fun i _ => energy_nonneg p y (fun x => (hp x).le) (siteKey i)
    change 0 ≤ siteForm J K y at non
    have one : 0 ≤ 1-pair p y y := by linarith
    change d/17 ≤ 1-pair p y y
    nlinarith only [h,dl,mul_nonneg (sub_nonneg.mpr d1) one]
  let i₀ : Tile m := (0,0)
  have up (i : Tile m) : checkerboardGap J K ≤ energy p (colorKey false) (observable i (false,false)) :=
    csInf_le (show BddBelow E from ⟨_,lower⟩) (mem i)
  refine ⟨expr ▸ le_csInf (show E.Nonempty from ⟨_,mem i₀⟩) lower,?_⟩
  cases he : hasEven J with
  | false =>
    have H := (up i₀).trans (color_energy_le_one J K i₀ (false,false))
    simp only [activation,he,Bool.false_eq_true,if_false,neg_zero,Real.exp_zero,mul_one]
    linarith [Real.one_le_exp (show 0 ≤ 16*w by positivity)]
  | true =>
    obtain ⟨i,hi⟩ : ∃ i,unfrustrated J i=true := of_decide_eq_true he
    have H := (up i).trans (even_color_energy J K w hK hw hn i (false,false) hi)
    simpa only [activation,he,if_true,sub_eq_add_neg,Real.exp_add,mul_assoc] using H

end PlaquetteGap.Ising
