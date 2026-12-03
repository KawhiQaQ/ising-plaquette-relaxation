import PlaquetteGap.ExactTable
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
open Square
variable {m : ℕ} [NeZero m]
def sideMarginal (J : Couplings m) (K : ℝ) (b : Bool) :=
  marginalMap (gibbs J K) (colorKey (!b)) (colorKey b)
def sideCorner (b d : Bool) : Corner := (d,if d then !b else b)
def localSpin (i : Tile m) (b d : Bool) := observable i (sideCorner b d)
def localProduct (i : Tile m) (b : Bool) (s : SpinState m) := (productSign (readSide b s i) : ℝ)
def aK (K : ℝ) := Real.tanh (2*K)
def zK (K : ℝ) := (aK K)^2

theorem z_range (K : ℝ) : 0≤zK K ∧ zK K<1 := by
  have pos := Real.exp_pos (4*K)
  have h : |aK K|<1 := by
    dsimp [aK]; rw [← exp_ratio_constant,abs_lt]
    constructor
    · apply (lt_div_iff₀ (by positivity)).2; linarith
    · apply (div_lt_one (by positivity)).2; linarith
  have p1 : 0<1-aK K := sub_pos.mpr (abs_lt.mp h).2
  have p2 : 0<1+aK K := by linarith [(abs_lt.mp h).1]
  exact ⟨sq_nonneg _,by dsimp [zK]; nlinarith only [mul_pos p1 p2]⟩

theorem full_local (J : Couplings m) (K : ℝ) (i : Tile m) (b : Bool) :
    composeTables (half J K i (!b)) (half J K i b)=fullTable (pattern J i) b (aK K) := by
  funext u v; simp [composeTables,fullTable,half_table,aK]
theorem full_rows (J : Couplings m) (K : ℝ) (i : Tile m) (b : Bool) (u : Side) :
    (∑ v,fullTable (pattern J i) b (aK K) u v)=1 := by
  rw [← full_local J K]
  simp only [composeTables]
  rw [sum_comm]
  simp only [← mul_sum,half,boltzmann_sum,mul_one]
theorem full_pos (J : Couplings m) (K : ℝ) (i : Tile m) (b : Bool) (u v : Side) :
    0 ≤ fullTable (pattern J i) b (aK K) u v := by
  rw [← full_local J K]; exact sum_nonneg fun _ _ => mul_nonneg (boltzmann_pos _ _).le (boltzmann_pos _ _).le

theorem full_lift (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool) (F : (Tile m → Side) → ℝ) :
    sideMarginal J K b (liftSide b F) = liftSide b (parallel (fun i => fullTable (pattern J i) b (aK K)) F) := by
  change refreshMap (gibbs J K) (colorKey (!b)) (refreshMap (gibbs J K) (colorKey b) (refreshMap (gibbs J K) (colorKey (!b)) (liftSide b F)))=_
  rw [lift_fixed _ (gibbs_pos J K),half_refresh J K hj,half_refresh J K hj,Bool.not_not,parallel_compose]
  simp_rw [full_local J K]

theorem local_action (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool) (i : Tile m) (g : Side → ℝ) :
    sideMarginal J K b (fun s => g (readSide b s i)) =
    fun s => localAct (fullTable (pattern J i) b (aK K)) g (readSide b s i) := by
  have h := full_lift J K hj b (fun x => g (x i))
  rw [parallel_observable _ (fun i => full_rows J K i b) i g] at h
  exact h

theorem bit_model (i : Tile m) (b d : Bool) (s : SpinState m) :
    (bitSign d (readSide b s i) : ℝ)=localSpin i b d s := by
  cases d <;> simp [bitSign,readSide,sideAt,sideCorner,localSpin,observable,spin_signed]

theorem spin_action (J : Couplings m) (K : ℝ) (hj : noWeak J) (b d : Bool) (i : Tile m) :
    sideMarginal J K b (localSpin i b d) = (zK K/2) •
      (localSpin i b d + (if unfrustrated J i then (phase (pattern J i) b : ℝ) else 0) • localSpin i b (!d)) := by
  have h := local_action J K hj b i (fun v => (bitSign d v : ℝ))
  simp only [bit_model,full_spin,parity_model] at h
  rw [h]
  funext x
  cases he : unfrustrated J i <;> simp [he,zK]

theorem product_action (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool) (i : Tile m)
    (hev : unfrustrated J i=true) :
    sideMarginal J K b (localProduct i b) = fun s =>
    (zK K*(2+zK K)*(phase (pattern J i) b : ℝ)+(zK K)^2*localProduct i b s)/4 := by
  have h := local_action J K hj b i (fun v => (productSign v : ℝ))
  simp only [full_product _ _ _ _ ((parity_model J i).trans hev)] at h
  exact h

theorem product_mean (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool) (i : Tile m)
    (hev : unfrustrated J i=true) :
    meanP (gibbs J K) (localProduct i b) = (phase (pattern J i) b : ℝ)*zK K/(2-zK K) := by
  let p := gibbs J K
  let z := zK K
  let e := (phase (pattern J i) b : ℝ)
  let g := localProduct i b
  have hp : meanP p (sideMarginal J K b g)=meanP p g := by
    change meanP p (refreshMap p (colorKey (!b)) (refreshMap p (colorKey b) (refreshMap p (colorKey (!b)) g)))=_
    simp only [mean_refresh p _ (gibbs_pos J K)]
  rw [product_action J K hj b i hev] at hp
  change meanP p (fun s => (z*(2+z)*e+z^2*g s)/4)=meanP p g at hp
  have he : meanP p (fun s => (z*(2+z)*e+z^2*g s)/4)=(z*(2+z)*e+z^2*meanP p g)/4 := by
    unfold meanP
    simp only [← mul_div_assoc,mul_add,mul_left_comm (p _) (z^2),sum_add_distrib,
      ← sum_div,← sum_mul,← mul_sum,show ∑ x,p x=1 from gibbs_sum J K,one_mul]
  rw [he] at hp
  have hz := z_range K
  have hh : 0<2-z := by dsimp [z]; linarith [hz.2]
  apply (eq_div_iff hh.ne').2
  change meanP p g*(2-z)=e*z
  have factor : (meanP p g*(2-z)-e*z)*(2+z)=0 := by linarith only [hp]
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (by dsimp [z]; linarith [hz.1]))

theorem phase_sq (j : Word) (b : Bool) : (phase j b : ℝ)^2=1 := by
  unfold phase
  simp only [Int.cast_mul,spin_signed,mul_pow]
  cases view j (false,false) <;> cases view j (true,!b) <;> norm_num [spin]
theorem product_pair (J : Couplings m) (K : ℝ) (b d : Bool) (i : Tile m) :
    pair (gibbs J K) (localSpin i b d) (localSpin i b (!d)) = meanP (gibbs J K) (localProduct i b) := by
  apply sum_congr rfl; intro s _
  dsimp [localProduct,productSign,readSide,sideAt,localSpin,sideCorner,observable]
  cases d <;> simp [spin_signed] <;> ring

end PlaquetteGap.Ising
