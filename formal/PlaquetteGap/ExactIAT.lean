import PlaquetteGap.ExactDynamics
import PlaquetteGap.Average
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
open Square
variable {m : ℕ} [NeZero m]

theorem lag_of_side (J : Couplings m) (K : ℝ) (b : Bool) (h : SpinState m → ℝ)
    (fixed : refreshMap (gibbs J K) (colorKey (!b)) h=h) (n : ℕ) :
    pair (gibbs J K) h ((sweep J K)^[n] h)=pair (gibbs J K) h ((sideMarginal J K b)^[n] h) := by
  cases b with
  | true =>
    have z := projected_iterates (gibbs J K) (gibbs_pos J K) (colorKey false) (colorKey true) h fixed n
    exact congrArg (pair (gibbs J K) h) z.1
  | false =>
    let P := refreshMap (gibbs J K) (colorKey true)
    have z := projected_iterates (gibbs J K) (gibbs_pos J K) (colorKey true) (colorKey false) h fixed n
    calc _ = pair (gibbs J K) (P h) ((sweep J K)^[n] h) := congrArg (fun v => pair (gibbs J K) v ((sweep J K)^[n] h)) fixed.symm
         _ = pair (gibbs J K) h (P ((sweep J K)^[n] h)) := projection_symm _ h _ (gibbs_pos J K) (colorKey true)
         _ = _ := congrArg (pair (gibbs J K) h) z.2.1

theorem shade_side (b d : Bool) : shade (sideCorner b d)=b := by cases b <;> cases d <;> rfl
theorem spin_slow_mode (J : Couplings m) (K : ℝ) (hj : noWeak J) (b d : Bool) (i : Tile m)
    (hev : unfrustrated J i=true) :
    let L := sideMarginal J K b
    let e := (phase (pattern J i) b : ℝ)
    let h := localSpin i b d + e • localSpin i b (!d)
    L h=zK K • h := by
  dsimp only
  rw [map_add,map_smul,spin_action J K hj,spin_action J K hj]
  simp only [hev,if_true,Bool.not_not]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  nlinarith only [congrArg (fun a : ℝ => zK K*a*localSpin i b d x) (phase_sq (pattern J i) b)]

theorem eigen_iterate {E : Type*} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] E) (h : E) (a : ℝ)
    (he : L h=a • h) (n : ℕ) : L^[n] h=(a^n) • h := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',ih,map_smul,he,smul_smul,pow_succ]

theorem exact_spin_lag (J : Couplings m) (K : ℝ) (hj : noWeak J) (b d : Bool) (i : Tile m) (n : ℕ) :
    let h := localSpin i b d
    let z := zK K
    pair (gibbs J K) h ((sweep J K)^[n+1] h) =
      if unfrustrated J i then z^(n+1)/(2-z) else (z/2)^(n+1) := by
  let p := gibbs J K
  let h := localSpin i b d
  let h' := localSpin i b (!d)
  let e := (phase (pattern J i) b : ℝ)
  let z := zK K
  let L := sideMarginal J K b
  have hy : refreshMap p (colorKey (!b)) h=h := by
    simpa only [h,localSpin,shade_side] using keeps_spin p (gibbs_pos J K) i (sideCorner b d)
  dsimp only
  rw [lag_of_side J K b h hy]
  have unit : pair p h h=1 := spin_unit J K i _
  cases he : unfrustrated J i with
  | false =>
    have act : L h=(z/2) • h := by simpa only [he,Bool.false_eq_true,if_false,zero_smul,add_zero] using spin_action J K hj b d i
    have hh := eigen_iterate L h _ act (n+1)
    change pair p h (L^[n+1] h)=_
    rw [hh,pair_scale_r,unit,mul_one]; rfl
  | true =>
    let mode := h+e • h'
    have act : L h=(z/2) • mode := by simpa only [he,if_true] using spin_action J K hj b d i
    have modeAct : L mode=z • mode := spin_slow_mode J K hj b d i he
    have atN : L^[n+1] h=(z^n*(z/2)) • mode := by
      have mapScale (n : ℕ) : L^[n] ((z/2) • mode)=(z/2) • (L^[n] mode) := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply',iterate_succ_apply' L n mode,ih,map_smul]
      rw [iterate_succ_apply,act,mapScale,eigen_iterate L mode z modeAct,smul_smul,mul_comm]
    have cross : pair p h h'=e*z/(2-z) := (product_pair J K b d i).trans (product_mean J K hj b i he)
    have hmode : pair p h mode = 1 + e*(e*z/(2-z)) := by
      change pair p h (h+e • h') = _
      rw [pair_comm,pair_add_l,pair_comm p (e • h'),pair_scale_r,cross,unit]
    change pair p h (L^[n+1] h)=_
    rw [atN,pair_scale_r,hmode]
    change _=z^(n+1)/(2-z)
    have nz : 2-z≠0 := by dsimp [z]; linarith [(z_range K).2]
    have e2 : e^2=1 := phase_sq _ _
    field_simp
    rw [pow_succ]
    linear_combination (z^n*z^2)*e2

theorem exact_spin_IAT (J : Couplings m) (K : ℝ) (hj : noWeak J) (i : Tile m) (c : Corner) :
    let z := zK K
    spinIAT J K (i,c) = if unfrustrated J i then 1+2*z/((2-z)*(1-z)) else (2+z)/(2-z) := by
  let z := zK K
  let b := shade c
  let d := c.1
  have hcorner : sideCorner b d=c := by rcases c with ⟨a,e⟩; cases a <;> cases e <;> rfl
  let h := localSpin i b d
  have hh : h=observable i c := congrArg (observable i) hcorner
  change 1+2*(∑' n : ℕ,pair (gibbs J K) (observable i c) ((sweep J K)^[n+1] (observable i c)))=_
  rw [← hh]
  have lag := exact_spin_lag J K hj b d i
  change ∀ n, pair (gibbs J K) h ((sweep J K)^[n+1] h) = if unfrustrated J i then z^(n+1)/(2-z) else (z/2)^(n+1) at lag
  simp_rw [lag]
  have zr : 0 ≤ z ∧ z<1 := z_range K
  have num : 0 ≤ z/2 := div_nonneg zr.1 (by norm_num)
  have den : z/2<1 := by linarith [zr.2]
  have sumgeom (r : ℝ) (hn : 0≤r) (hr : r<1) : ∑' n : ℕ,r^(n+1) = r/(1-r) := by
    simpa only [pow_succ,div_eq_mul_inv,mul_comm r] using
      ((hasSum_geometric_of_lt_one hn hr).mul_right r).tsum_eq
  cases e : unfrustrated J i <;> simp only [e,Bool.false_eq_true,if_false,if_true,tsum_div_const,
    sumgeom z zr.1 zr.2,sumgeom (z/2) num den]
  all_goals
    have nz : 2-zK K≠0 := by linarith [(z_range K).2]
    have n1 : 1-zK K≠0 := by linarith [(z_range K).2]
    have nz2 : 1-zK K/2≠0 := by linarith [(z_range K).2]
    dsimp only [z] at *
    field_simp [nz,n1,nz2] <;> ring

theorem exact_mean_IAT (J : Couplings m) (K : ℝ) (hj : noWeak J) :
    let z := zK K
    averageIAT J K=(2+z)/(2-z)+2*fraction J*z^2/((2-z)*(1-z)) := by
  let z := zK K
  let O := (2+z)/(2-z)
  let D := 2*z^2/((2-z)*(1-z))
  have zr := (z_range K).2
  have nz : 2-z≠0 := by dsimp [z]; linarith
  have nz' : 1-z≠0 := by dsimp [z]; linarith
  have site (i : Tile m) (c : Corner) : spinIAT J K (i,c)=O+(if unfrustrated J i then (1:ℝ) else 0)*D := by
    rw [exact_spin_IAT J K hj]; cases e : unfrustrated J i
    · simp [O,z]
    · change 1+2*z/((2-z)*(1-z))=O+(if true then (1:ℝ) else 0)*D
      dsimp [O,D]; field_simp; ring
  unfold averageIAT
  rw [Fintype.sum_prod_type (spinIAT J K),sum_comm]
  simp_rw [site,sum_add_distrib,← sum_mul,indicator_mean]
  have M : (Fintype.card (Tile m) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul,Fintype.card_bool]
  dsimp [O,D,z]
  field_simp <;> ring

end PlaquetteGap.Ising
