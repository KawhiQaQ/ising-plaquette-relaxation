import PlaquetteGap.SweepGap
noncomputable section
open Finset
namespace PlaquetteGap.Ising

/-- Bounds in units of sweeps or inverse rate, with a common pair of constants. -/
def comparable (lo hi x reference : ℝ) : Prop := lo*reference ≤ x ∧ x ≤ hi*reference

theorem reciprocal_bounds {a b t g : ℝ} (ha : 0<a) (hb : 0<b)
    (h : a*Real.exp (-t) ≤ g ∧ g ≤ b*Real.exp (-t)) :
    comparable b⁻¹ a⁻¹ g⁻¹ (Real.exp t) := by
  have hg := lt_of_lt_of_le (mul_pos ha (Real.exp_pos _)) h.1
  have l := inv_anti₀ hg h.2
  have u := inv_anti₀ (mul_pos ha (Real.exp_pos _)) h.1
  simpa only [comparable,mul_inv_rev,Real.exp_neg,inv_inv,mul_comm (Real.exp t)] using And.intro l u

/-- Both relaxation times, the spatially averaged stationary spin IAT and each
even-tile spin IAT. Constants are chosen before the system size, disorder,
positions of weak bonds, frustration layout and K. -/
theorem connected_main (W : ℝ) (hW : 0 ≤ W) (hρ : 4*Real.tanh (2*W)<1) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ (m : ℕ) [NeZero m] (J : Couplings m) (K : ℝ),
      0 ≤ K → WeakBound J W →
      comparable lo hi (continuousGap J K)⁻¹ (Real.exp (activation J K)) ∧
      comparable lo hi (checkerboardGap J K)⁻¹ (Real.exp (activation J K)) ∧
      comparable lo hi (averageIAT J K) (1+fraction J*Real.exp (4*K)) ∧
      (∀ (i : Tile m) (c : Corner), unfrustrated J i=true →
        comparable lo hi (spinIAT J K (i,c)) (Real.exp (4*K))) := by
  let r := 4*Real.tanh (2*W)
  let A := (1-r)*Real.exp (-16*W)/1024
  let B := (1-r)*Real.exp (-16*W)/(17*1024)
  let D := 64*Real.exp (16*W)
  let E := Real.exp (-(16*W))/128
  let F := 8192*(spread W)^2*Real.exp (16*W)
  let lo := min D⁻¹ E
  let hi := max (max A⁻¹ B⁻¹) F
  have rr : 0<1-r := sub_pos.mpr hρ
  have pA : 0<A := by dsimp [A]; positivity
  have pB : 0<B := by dsimp [B]; positivity
  have pD : 0<D := by dsimp [D]; positivity
  have pE : 0<E := by dsimp [E]; positivity
  have lower : 0<lo := lt_min (inv_pos.mpr pD) pE
  have upper : 0<hi := lt_of_lt_of_le (inv_pos.mpr pA) ((le_max_left ..).trans (le_max_left ..))
  refine ⟨lo,hi,lower,upper,?_⟩
  intro m _ J K hK hw
  have ct := reciprocal_bounds pA pD (continuous_gap_bounds J K W hK hw hW hρ)
  have sw := reciprocal_bounds pB pD (sweep_gap_bounds J K W hK hw hW hρ)
  have av := average_IAT_bounds J K W hK hw hW hρ
  have enlarge {a b x y : ℝ} (hy : 0 ≤ y) (al : lo≤a) (bu : b≤hi) (h : comparable a b x y) :
      comparable lo hi x y := ⟨(mul_le_mul_of_nonneg_right al hy).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right bu hy)⟩
  have frac : 0 ≤ fraction J := by unfold fraction; positivity
  refine ⟨enlarge (Real.exp_pos _).le (min_le_left ..) ((le_max_left ..).trans (le_max_left ..)) ct,
    enlarge (Real.exp_pos _).le (min_le_left ..) ((le_max_right ..).trans (le_max_left ..)) sw,
    enlarge (by positivity) (min_le_right ..) (le_max_right ..) av,?_⟩
  intro i c he
  apply enlarge (Real.exp_pos _).le (a := E) (b := F) (min_le_right ..) (le_max_right ..)
  refine ⟨?_,all_spin_IAT_upper J K W hK hw hW hρ i c⟩
  have hh := (local_spin_bounds J K W hK hw hW i c).2 he
  rw [sub_eq_add_neg,Real.exp_add] at hh
  dsimp [E]
  nlinarith only [hh,mul_pos (Real.exp_pos (4*K)) (Real.exp_pos (-(16*W)))]
end PlaquetteGap.Ising
