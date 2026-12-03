import PlaquetteGap.Continuous

noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

/-- Unit-rate single-site clocks, plus a joint conditional heat bath on tile i at rate r i. -/
def targetedForm (J : Couplings m) (K : ℝ) (r : Tile m → ℝ) (f : SpinState m → ℝ) :=
  siteForm J K f + ∑ i, r i * energy (gibbs J K) (outside (fun _ => false) i) f

def targetedGap (J : Couplings m) (K : ℝ) (r : Tile m → ℝ) :=
  sInf {e : ℝ | ∃ f : SpinState m → ℝ, expect (gibbs J K) f = 0 ∧
    pair (gibbs J K) f f = 1 ∧ targetedForm J K r f = e}

def parityRate (J : Couplings m) (b : ℝ) (i : Tile m) : ℝ :=
  if unfrustrated J i then b else 0

theorem targeted_form_lower (J : Couplings m) (K w d : ℝ) (r : Tile m → ℝ)
    (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w) (hd : 0 ≤ d)
    (cover : ∀ i, d ≤ tileRate w K (unfrustrated J i) + r i)
    (f : SpinState m → ℝ) (h0 : expect (gibbs J K) f = 0) :
    ((1-4*Real.tanh (2*w))*d)*pair (gibbs J K) f f ≤ targetedForm J K r f := by
  let p := gibbs J K
  have ht : 0 ≤ Real.tanh (2*w) := by
    rw [← exp_ratio_constant]
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
  have hb := block_gap p (gibbs_pos J K) (gibbs_sum J K) (influenceMatrix m w)
    (influence_nonnegative w hn) (gibbs_influence J K w hw hn) (4*Real.tanh (2*w))
    (mul_nonneg (by norm_num) ht) (fun i => (influence_row w i).le) (fun _ => false) f h0
  let B := fun i => energy p (outside (fun _ => false) i) f
  have loc (i : Tile m) : d*B i ≤ (∑ c, energy p (siteKey (i,c)) f) + r i*B i := by
    have h := mul_le_mul_of_nonneg_right (cover i)
      (energy_nonneg p f (fun x => (gibbs_pos J K x).le) (outside (fun _ => false) i))
    change d*B i ≤ (_ + r i)*B i at h
    rw [add_mul] at h
    exact h.trans (add_le_add (tile_comparison J K w hK hw hn i f) le_rfl)
  calc
    _ = d*((1-4*Real.tanh (2*w))*pair p f f) := by ring
    _ ≤ d*∑ i,B i := mul_le_mul_of_nonneg_left hb hd
    _ ≤ ∑ i, ((∑ c, energy p (siteKey (i,c)) f) + r i*B i) := by
      rw [mul_sum]; exact sum_le_sum fun i _ => loc i
    _ = _ := by rw [sum_add_distrib]; unfold targetedForm siteForm; rw [Fintype.sum_prod_type (fun z : Site m => energy (gibbs J K) (siteKey z) f)]

theorem off_tile_spin_energy (J : Couplings m) (K : ℝ) (i j : Tile m) (c : Corner)
    (h : i ≠ j) : energy (gibbs J K) (outside (fun _ => false) j) (observable i c) = 0 := by
  have fix (x : SpinState m) : observable i c (outside (fun _ => false) j x) = observable i c x := by
    simp [observable,outside,update_of_ne h]
  have he (x) := refresh_constant_on (gibbs J K) (gibbs_pos J K) (outside (fun _ => false) j) (observable i c) x
  simp_rw [fix] at he
  simp only [energy,he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sum_const_zero]

theorem targeted_spin_upper (J : Couplings m) (K : ℝ) (r : Tile m → ℝ) (hr : ∀ i, 0 ≤ r i)
    (i : Tile m) (c : Corner) :
    targetedGap J K r ≤ siteForm J K (observable i c) + r i := by
  let f := observable i c
  let B := fun j => energy (gibbs J K) (outside (fun _ => false) j) f
  have hE : B i ≤ 1 := by
    rw [← spin_unit J K i c]
    apply (energy_le_trial (gibbs J K) f (gibbs_pos J K) (outside (fun _ => false) i) (fun _ => 0)).trans_eq
    apply sum_congr rfl; intro x _; dsimp; ring
  have hsum : (∑ j, r j * B j) = r i * B i := by
    apply sum_eq_single i
    · intro j _ h; change r j * energy _ _ (observable i c) = 0
      rw [off_tile_spin_energy J K i j c h.symm,mul_zero]
    · simp
  have hlow : ∀ g : SpinState m → ℝ, 0 ≤ targetedForm J K r g := by
    intro g
    apply add_nonneg
    · exact sum_nonneg fun v _ => energy_nonneg _ _ (fun x => (gibbs_pos J K x).le) _
    · exact sum_nonneg fun j _ => mul_nonneg (hr j) (energy_nonneg _ _ (fun x => (gibbs_pos J K x).le) _)
  have hu : targetedGap J K r ≤ targetedForm J K r f := by
    apply csInf_le
    · exact ⟨0,fun _ ⟨g,_,_,he⟩ => he ▸ hlow g⟩
    · exact ⟨f,spin_expectation J K i c,spin_unit J K i c,rfl⟩
  change targetedGap J K r ≤ siteForm J K f + ∑ j,r j * B j at hu
  rw [hsum] at hu
  exact hu.trans (add_le_add_right (by simpa using mul_le_mul_of_nonneg_left hE (hr i)) _)

theorem targeted_gap_lower (J : Couplings m) (K w d : ℝ) (r : Tile m → ℝ)
    (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w) (hd : 0 ≤ d)
    (hc : ∀ i, d ≤ tileRate w K (unfrustrated J i) + r i) :
    (1-4*Real.tanh (2*w))*d ≤ targetedGap J K r := by
  apply le_csInf
  · let i : Tile m := (0,0)
    let c : Corner := (false,false)
    exact ⟨_,observable i c,spin_expectation J K i c,spin_unit J K i c,rfl⟩
  · rintro e ⟨f,h0,h1,rfl⟩
    simpa only [h1,mul_one] using targeted_form_lower J K w d r hK hw hn hd hc f h0

/-- Exactly the even tiles have additional rate-one four-spin heat baths. -/
theorem parity_targeted_refresh (J : Couplings m) (K w : ℝ)
    (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w) (hmix : 4*Real.tanh (2*w)<1) :
    0 < (1-4*Real.tanh (2*w))*(Real.exp (-16*w)/1024) ∧
    (1-4*Real.tanh (2*w))*(Real.exp (-16*w)/1024) ≤ targetedGap J K (parityRate J 1) ∧
    targetedGap J K (parityRate J 1) ≤ 2 := by
  have pos (i) : 0 ≤ parityRate J 1 i := by unfold parityRate; split <;> norm_num
  have small : Real.exp (-16*w)/1024 ≤ 1 := by
    linarith [Real.exp_le_one_iff.mpr (show -16*w ≤ 0 by linarith)]
  refine ⟨mul_pos (sub_pos.mpr hmix) (by positivity),?_,?_⟩
  · apply targeted_gap_lower J K w _ _ hK hw hn (by positivity)
    intro i
    cases h : unfrustrated J i
    · simp [tileRate,parityRate,h,div_eq_mul_inv]
    · simp only [parityRate,h,if_true]
      have t : 0 ≤ tileRate w K true := by unfold tileRate; positivity
      linarith
  · let i : Tile m := (0,0)
    let c : Corner := (false,false)
    have h := targeted_spin_upper J K (parityRate J 1) pos i c
    have hrate : parityRate J 1 i ≤ 1 := by unfold parityRate; split <;> norm_num
    linarith [spinForm_le_one J K i c]

/-- An omitted even tile retains the activated upper bound regardless of clocks on other tiles. -/
theorem missed_even_refresh (J : Couplings m) (K w : ℝ) (r : Tile m → ℝ)
    (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w) (hr : ∀ j,0 ≤ r j)
    (i : Tile m) (hev : unfrustrated J i=true) :
    targetedGap J K r ≤ 64*Real.exp (16*w-4*K) + r i := by
  exact (targeted_spin_upper J K r hr i (false,false)).trans
    (add_le_add (even_spinForm J K w hK hw hn i (false,false) hev) le_rfl)

end PlaquetteGap.Ising
