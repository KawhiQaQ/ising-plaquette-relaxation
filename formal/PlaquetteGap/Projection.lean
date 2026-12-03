import PlaquetteGap.Spectral
noncomputable section
open Finset
namespace PlaquetteGap
variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]

def refreshMap (p : Ω → ℝ) (key : Ω → κ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun := refresh p key
  map_add' a b := by
    funext x
    simp only [refresh,meanAt,weightedSum,Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' c a := by
    funext x
    simp only [refresh,meanAt,weightedSum,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      mul_left_comm _ c,← mul_sum,mul_div_assoc]

def meanP (p f : Ω → ℝ) := ∑ x,p x*f x
def meanMap (p : Ω → ℝ) : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun f _ := meanP p f
  map_add' a b := by ext x; simp [meanP,mul_add,sum_add_distrib]
  map_smul' c a := by ext x; simp only [meanP,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ c,← mul_sum]

theorem pair_comm (p f g : Ω → ℝ) : pair p f g = pair p g f :=
  sum_congr rfl fun x _ => by ring
theorem pair_add_l (p f g h : Ω → ℝ) : pair p (f+g) h = pair p f h + pair p g h := by
  simp [pair,mul_add,add_mul,sum_add_distrib]
theorem pair_sub_l (p f g h : Ω → ℝ) : pair p (f-g) h = pair p f h - pair p g h := by
  simp [pair,mul_sub,sub_mul,sum_sub_distrib]
theorem pair_sub_r (p f g h : Ω → ℝ) : pair p f (g-h) = pair p f g - pair p f h := by
  simp [pair,mul_sub,sub_mul,sum_sub_distrib]
theorem pair_scale_r (p f g : Ω → ℝ) (a : ℝ) : pair p f (a • g) = a*pair p f g := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intro x _; ring
theorem pair_nonneg (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) : 0 ≤ pair p f f :=
  sum_nonneg fun x _ => by nlinarith only [mul_nonneg (hp x).le (sq_nonneg (f x))]
theorem pair_zero_iff (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) : pair p f f=0 ↔ f=0 := by
  constructor
  · intro h; funext x
    have hle : p x*f x*f x ≤ pair p f f :=
      single_le_sum (f := fun i => p i*f i*f i) (fun i _ => by nlinarith only [mul_nonneg (hp i).le (sq_nonneg (f i))]) (mem_univ x)
    rw [h] at hle
    change f x=0
    by_contra hh
    nlinarith only [hle,mul_pos (hp x) (sq_pos_of_ne_zero hh)]
  · rintro rfl; simp [pair]
theorem pair_mean (p f g : Ω → ℝ) : pair p f (meanMap p g) = meanP p f * meanP p g := by
  exact (sum_mul _ _ _).symm

theorem mean_refresh (p f : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    meanP p (refreshMap p key f)=meanP p f := by
  have h := centered_orthogonal p f hp key (fun _ => 1)
  simp only [mul_one,mul_sub,sum_sub_distrib] at h
  change (∑ x,p x*refresh p key f x)=_
  unfold meanP; linarith

theorem projection_symm (p f g : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    pair p (refreshMap p key f) g = pair p f (refreshMap p key g) := by
  have h₁ := centered_orthogonal p f hp key (meanAt p g key)
  have h₂ := centered_orthogonal p g hp key (meanAt p f key)
  change (∑ x,p x*(f x-refresh p key f x)*refresh p key g x)=0 at h₁
  change (∑ x,p x*(g x-refresh p key g x)*refresh p key f x)=0 at h₂
  simp only [mul_sub,sub_mul,sum_sub_distrib] at h₁ h₂
  change pair p (refresh p key f) g = pair p f (refresh p key g)
  change pair p f (refresh p key g) - pair p (refresh p key f) (refresh p key g)=0 at h₁
  change pair p g (refresh p key f) - pair p (refresh p key g) (refresh p key f)=0 at h₂
  rw [pair_comm p g,pair_comm p (refresh p key g)] at h₂
  linarith
theorem projection_idem (p f : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    refreshMap p key (refreshMap p key f) = refreshMap p key f := refresh_idempotent p hp key f

theorem energy_pair (p f : Ω → ℝ) (key : Ω → κ) :
    energy p key f = pair p (f-refreshMap p key f) (f-refreshMap p key f) :=
  sum_congr rfl fun _ _ => by dsimp [refreshMap]; ring

theorem projection_loss (p f : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    pair p f f = energy p key f + pair p (refreshMap p key f) (refreshMap p key f) := by
  have h := projection_symm p f (refreshMap p key f) hp key
  rw [projection_idem p f hp key] at h
  rw [energy_pair,pair_sub_l,pair_sub_r,pair_sub_r,pair_comm p (refreshMap p key f) f]
  linarith

theorem energy_zero_iff (p f : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    energy p key f=0 ↔ f=refreshMap p key f := by
  rw [energy_pair,pair_zero_iff p _ hp,sub_eq_zero]
end PlaquetteGap
