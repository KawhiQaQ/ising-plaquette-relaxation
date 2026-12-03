import PlaquetteGap.BlockGap
import PlaquetteGap.SpinCost
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

/-- Poincaré variational definition of the spectral gap for unit-rate site clocks. -/
def continuousGap (J : Couplings m) (K : ℝ) :=
  sInf {e : ℝ | ∃ f : SpinState m → ℝ, expect (gibbs J K) f=0 ∧
    pair (gibbs J K) f f=1 ∧ siteForm J K f=e}
def hasEven (J : Couplings m) : Bool := decide (∃ i, unfrustrated J i=true)
def activation (J : Couplings m) (K : ℝ) := if hasEven J then 4*K else 0

theorem spin_unit (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    pair (gibbs J K) (observable i c) (observable i c)=1 := by
  calc _ = ∑ x,gibbs J K x := by
         apply sum_congr rfl; intro x _; dsimp [observable]; cases x i c <;> simp [spin]
       _ = _ := gibbs_sum J K

theorem zero_offsite (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) (v : Site m)
    (hne : (i,c) ≠ v) : energy (gibbs J K) (siteKey v) (observable i c)=0 := by
  have h (x : SpinState m) : observable i c (siteKey v x) = observable i c x := by simp [observable,siteKey,mask,hne]
  have he (x) := refresh_constant_on (gibbs J K) (gibbs_pos J K) (siteKey v) (observable i c) x
  simp_rw [h] at he
  simp only [energy,he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero]

theorem spinForm (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    siteForm J K (observable i c) = energy (gibbs J K) (siteKey (i,c)) (observable i c) := by
  unfold siteForm
  exact sum_eq_single (i,c) (fun b _ h => zero_offsite J K i c b h.symm) (by simp)

theorem spinForm_le_one (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    siteForm J K (observable i c) ≤ 1 := by
  rw [spinForm,← spin_unit J K i c]
  apply (energy_le_trial (gibbs J K) (observable i c) (gibbs_pos J K) (siteKey (i,c)) (fun _ => 0)).trans_eq
  apply sum_congr rfl; intro x _; dsimp; ring

theorem even_spinForm (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (c : Corner) (hev : unfrustrated J i=true) :
    siteForm J K (observable i c) ≤ 64*Real.exp (16*w-4*K) := by
  rw [spinForm]
  apply (energy_le_trial (gibbs J K) (observable i c) (gibbs_pos J K) (siteKey (i,c))
    (adjacentPrediction J i c)).trans
  have ho : (i, Square.opposite c) ≠ (i,c) := by
    rcases c with ⟨a,b⟩; cases b <;> simp [Square.opposite]
  simpa [residualCost,adjacentPrediction,observable,siteKey,mask,ho] using prediction_cost J K w hK hw hn i c hev

theorem min_tileRate (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (i : Tile m) :
    tileRate w K (hasEven J) ≤ tileRate w K (unfrustrated J i) := by
  have he : unfrustrated J i=true → hasEven J=true := fun h => decide_eq_true (show ∃ v, _ from ⟨i,h⟩)
  unfold tileRate
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply inv_anti₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  cases ha : hasEven J <;> cases hb : unfrustrated J i <;> simp_all <;> linarith

theorem continuous_form_lower (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (hr : 4*Real.tanh (2*w)<1)
    (f : SpinState m → ℝ) (h0 : expect (gibbs J K) f=0) :
    ((1-4*Real.tanh (2*w))*tileRate w K (hasEven J))*pair (gibbs J K) f f ≤ siteForm J K f := by
  let p := gibbs J K
  let r := 4*Real.tanh (2*w)
  let d := tileRate w K (hasEven J)
  have hT : 0 ≤ Real.tanh (2*w) := by
    rw [← exp_ratio_constant]; exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hz := block_gap p (gibbs_pos J K) (gibbs_sum J K) (influenceMatrix m w) (influence_nonnegative w hn)
    (gibbs_influence J K w hw hn) r (mul_nonneg (by norm_num) hT) (fun i => (influence_row w i).le)
    (fun _ => false) f h0
  have hd : 0 ≤ d := by dsimp [d,tileRate]; positivity
  calc
    _ = d*((1-r)*pair p f f) := by ring
    _ ≤ d*(∑ i,energy p (outside (fun _ => false) i) f) := mul_le_mul_of_nonneg_left hz hd
    _ ≤ ∑ i,∑ c,energy p (siteKey (i,c)) f := by
      rw [mul_sum]; apply sum_le_sum; intro i _
      exact (mul_le_mul_of_nonneg_right (min_tileRate J K w hK i)
        (energy_nonneg p f (fun x => (gibbs_pos J K x).le) _)).trans (tile_comparison J K w hK hw hn i f)
    _ = _ := (Fintype.sum_prod_type (fun z : Site m => energy p (siteKey z) f)).symm

theorem continuous_gap_bounds (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (hr : 4*Real.tanh (2*w)<1) :
    ((1-4*Real.tanh (2*w))*Real.exp (-16*w)/1024)*Real.exp (-(activation J K)) ≤ continuousGap J K ∧
    continuousGap J K ≤ (64*Real.exp (16*w))*Real.exp (-(activation J K)) := by
  let p := gibbs J K
  let E := {e : ℝ | ∃ f : SpinState m → ℝ, expect p f=0 ∧ pair p f f=1 ∧ siteForm J K f=e}
  have mem (i : Tile m) (c : Corner) : siteForm J K (observable i c) ∈ E :=
    ⟨_,spin_expectation J K i c,spin_unit J K i c,rfl⟩
  let i₀ : Tile m := (0,0)
  let c₀ : Corner := (false,false)
  have lo : ((1-4*Real.tanh (2*w))*Real.exp (-16*w)/1024)*Real.exp (-(activation J K)) ∈ lowerBounds E := by
    rintro e ⟨f,h0,h1,rfl⟩
    have h := continuous_form_lower J K w hK hw hn hr f h0
    rw [h1,mul_one] at h
    unfold tileRate at h
    simpa only [activation,Real.exp_neg,mul_inv_rev] using (show
      ((1-4*Real.tanh (2*w))*Real.exp (-16*w)/1024)*(Real.exp (activation J K))⁻¹ ≤ _ by
      convert h using 1 <;> simp only [activation,mul_inv_rev] <;> ring)
  have upper (i : Tile m) (c : Corner) : continuousGap J K ≤ siteForm J K (observable i c) :=
    csInf_le (show BddBelow E from ⟨_,lo⟩) (mem i c)
  refine ⟨le_csInf (show E.Nonempty from ⟨_,mem i₀ c₀⟩) lo,?_⟩
  cases hh : hasEven J with
  | false =>
    have he := (upper i₀ c₀).trans (spinForm_le_one J K i₀ c₀)
    simp only [activation,hh,Bool.false_eq_true,if_false,neg_zero,Real.exp_zero,mul_one]
    linarith [Real.one_le_exp (show 0 ≤ 16*w by positivity)]
  | true =>
    obtain ⟨i,hi⟩ : ∃ i,unfrustrated J i=true := of_decide_eq_true hh
    have he := (upper i c₀).trans (even_spinForm J K w hK hw hn i c₀ hi)
    simpa only [activation,hh,if_true,sub_eq_add_neg,Real.exp_add,mul_assoc] using he

end PlaquetteGap.Ising
