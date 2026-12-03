import PlaquetteGap.Colors
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
def scale (w K : ℝ) (e : Bool) := (4096:ℝ)*Real.exp (16*w)*Real.exp (if e then 4*K else 0)
def spread (w : ℝ) := 2/(1-4*Real.tanh (2*w))

theorem balance_rate (w K : ℝ) (e : Bool) : tileRate w K e * scale w K e = 4 := by
  unfold tileRate scale
  rw [show -16*w= -(16*w) by ring,Real.exp_neg]
  field_simp
  ring

theorem local_color_cost (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (k : SpinState m → ℝ) (b : Bool)
    (hk : refreshMap (gibbs J K) (colorKey (!b)) k=k) :
    Real.sqrt (energy (gibbs J K) (outside (fun _ => false) i) k) ≤
    Real.sqrt (scale w K (unfrustrated J i))*Real.sqrt (energy (gibbs J K) (colorKey b) k) := by
  let p := gibbs J K
  let d := tileRate w K (unfrustrated J i)
  let E := energy p (colorKey b) k
  have hsum : (∑ c : Corner, energy p (siteKey (i,c)) k) ≤ 4*E := by
    calc
      _ ≤ ∑ _ : Corner, E := sum_le_sum fun c _ => site_cost_color p (gibbs_pos J K) k b hk (i,c)
      _ = _ := by simp [E,Fintype.card_prod]
  have h := (tile_comparison J K w hK hw hn i k).trans hsum
  have hd : 0 < d := by dsimp [d,tileRate]; positivity
  have he : energy p (outside (fun _ => false) i) k ≤ scale w K (unfrustrated J i)*E := by
    apply le_of_mul_le_mul_left (a := d) _ hd
    rw [← mul_assoc,balance_rate]
    exact h
  rw [← Real.sqrt_mul (show 0 ≤ scale w K (unfrustrated J i) by unfold scale; positivity)]
  exact Real.sqrt_le_sqrt he

theorem local_spin_bounds (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (i : Tile m) (c : Corner) :
    1 ≤ spinIAT J K (i,c) ∧ (unfrustrated J i=true →
    Real.exp (4*K-16*w)/64 ≤ spinIAT J K (i,c)) := by
  let p := gibbs J K
  obtain ⟨u,_,_,ht,hz,_⟩ := actual_iat_resolvent J K i c
  let E := energy p (colorKey (shade c)) u
  let d := energy p (colorKey (shade c)) (observable i c)
  change 1 ≤ E*d at hz
  change spinIAT J K (i,c)=2*E-1 at ht
  have hE : 0 ≤ E := energy_nonneg _ _ (fun x => (gibbs_pos J K x).le) _
  have hd : d ≤ 1 := color_energy_le_one J K i c
  have eu : 1 ≤ E := by nlinarith only [hz,mul_le_mul_of_nonneg_left hd hE]
  refine ⟨by linarith,?_⟩
  intro hi
  have hc : d ≤ 64*Real.exp (16*w-4*K) := even_color_energy J K w hK hw hn i c hi
  have h := hz.trans (mul_le_mul_of_nonneg_left hc hE)
  have hh : Real.exp (4*K-16*w)/64 ≤ E := by
    rw [show 4*K-16*w= -(16*w-4*K) by ring,Real.exp_neg]
    have he := Real.exp_pos (16*w-4*K)
    field_simp
    nlinarith only [h]
  linarith

/-- Observable-level spatial estimate, before averaging over tiles or corners. -/
theorem spatial_IAT (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w)<1) (c : Corner) :
    ∃ A : Tile m → Tile m → ℝ, (∀ i j, 0 ≤ A i j) ∧
      (∀ i,∑ j,A i j ≤ spread w) ∧ (∀ j,∑ i,A i j ≤ spread w) ∧
      ∀ i, spinIAT J K (i,c)+1 ≤ 2*(∑ j,A i j*Real.sqrt (scale w K (unfrustrated J j)))^2 := by
  let p := gibbs J K
  obtain ⟨v,hv,row,col⟩ := spin_poisson_uniform J K w hw hn hr c
  let A := fun i j => osc (v i) j
  refine ⟨A,fun i j => osc_nonneg _ _,row,col,?_⟩
  intro i
  obtain ⟨u,hU,he,ht,_,_⟩ := actual_iat_resolvent J K i c
  let E := energy p (colorKey (shade c)) u
  let S := ∑ j,A i j*Real.sqrt (scale w K (unfrustrated J j))
  have h := localized_pair_bound p (observable i c) (v i) u (gibbs_pos J K)
    (fun j => outside (fun _ => false) j) (A i) (fun j => Real.sqrt (scale w K (unfrustrated J j))) E
    (fun x => by simpa only [refresh_outside,blockGen] using congrFun (hv i).symm x)
    (fun j => (Real.sqrt_le_sqrt (block_energy_le_osc p (v i) (gibbs_pos J K) (gibbs_sum J K)
      (fun _ => false) j)).trans_eq (Real.sqrt_sq (osc_nonneg _ _)))
    (fun j => local_color_cost J K w hK hw hn j u (shade c) hU)
  change |pair p (observable i c) u| ≤ S*Real.sqrt E at h
  change pair p (observable i c) u=E at he
  change spinIAT J K (i,c)=2*E-1 at ht
  have en : 0 ≤ E := energy_nonneg _ _ (fun x => (gibbs_pos J K x).le) _
  rw [he,abs_of_nonneg en] at h
  by_cases z : Real.sqrt E=0
  · have e0 := Real.sq_sqrt en; rw [z] at e0
    change _ ≤ 2*S^2
    nlinarith [sq_nonneg S]
  · have zp := lt_of_le_of_ne (Real.sqrt_nonneg E) (Ne.symm z)
    have h' : Real.sqrt E ≤ S :=
      le_of_mul_le_mul_right (calc Real.sqrt E*Real.sqrt E = E := Real.mul_self_sqrt en
                                   _ ≤ _ := h) zp
    have hh := (sq_le_sq₀ zp.le (zp.le.trans h')).2 h'
    change _ ≤ 2*S^2
    nlinarith [Real.sq_sqrt en]

theorem sum_IAT_by_corner (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w)<1) (c : Corner) :
    (∑ i : Tile m, (spinIAT J K (i,c)+1)) ≤ 2*(spread w)^2 * ∑ i : Tile m,scale w K (unfrustrated J i) := by
  obtain ⟨A,hA,row,col,h⟩ := spatial_IAT J K w hK hw hn hr c
  have hs : 0 ≤ spread w := div_nonneg (by norm_num) (sub_nonneg.mpr hr.le)
  have hh := spatial_schur A (fun j => Real.sqrt (scale w K (unfrustrated J j))) (spread w) hA hs row col
  have nz (i : Tile m) : 0 ≤ scale w K (unfrustrated J i) := by unfold scale; positivity
  simp only [Real.sq_sqrt (nz _)] at hh
  have hsum := sum_le_sum (s := univ) fun i _ => h i
  rw [← mul_sum] at hsum
  exact hsum.trans (by nlinarith only [hh])

end PlaquetteGap.Ising
