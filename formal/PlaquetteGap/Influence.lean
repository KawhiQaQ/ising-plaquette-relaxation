import Mathlib

/-! Sharp conditional expectation bound for two finite exponential tilts. -/
noncomputable section
open Finset
namespace PlaquetteGap
variable {ι : Type*} [Fintype ι]

/-- Odds-ratio form of the sharp extremal total-variation inequality. -/
theorem odds_difference (s m n : ℝ) (hs : 1 ≤ s) (hm : 0 ≤ m) (_hn : 0 ≤ n)
    (h : n*(1-m) ≤ s^2*m*(1-n)) : n-m ≤ (s-1)/(s+1) := by
  have hspos : 0 < s+1 := by linarith
  have hD : 0 < 1+(s^2-1)*m := by
    have hss : 0 ≤ s^2-1 := by nlinarith [sq_nonneg (s-1)]
    positivity
  apply (le_div_iff₀ hspos).2
  apply (le_of_mul_le_mul_right (a := 1+(s^2-1)*m) _ hD)
  have hex : n*(1+(s^2-1)*m) ≤ s^2*m := by nlinarith
  have hc := mul_le_mul_of_nonneg_right hex hspos.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (1-(s+1)*m))]

/-- The input consists of positive Gibbs tables and pointwise cross-ratio bounds;
no a priori total variation or mixing estimate is assumed. -/
theorem expect_le_of_crossRatio (p q f : ι → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (ps : ∑ i, p i = 1) (qs : ∑ i, q i = 1)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (ratio : ∀ i j, p i * q j ≤ s^2 * (q i * p j)) :
    (∑ i, p i*f i) - (∑ i, q i*f i) ≤ (s-1)/(s+1) := by
  let good (a : ι → ℝ) := ∑ i, a i*f i
  have split (a : ι → ℝ) (ha : ∑ i, a i = 1) :
      1-good a = ∑ i, a i*(1-f i) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,good,ha]
  apply odds_difference s _ _ hs
  · exact sum_nonneg fun i _ => mul_nonneg (hq i) (hf i).1
  · exact sum_nonneg fun i _ => mul_nonneg (hp i) (hf i).1
  change good p * (1-good q) ≤ s^2 * good q * (1-good p)
  rw [split q qs,split p ps, mul_assoc (s^2)]
  unfold good
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_right (ratio i j)
    (mul_nonneg (hf i).1 (sub_nonneg.mpr (hf j).2))
  linarith only [show p i*f i*(q j*(1-f j)) ≤ s^2*(q i*f i*(p j*(1-f j))) by
    convert h using 1 <;> ring]

theorem exp_ratio_constant (w : ℝ) :
    (Real.exp (4*w)-1)/(Real.exp (4*w)+1)=Real.tanh (2*w) := by
  rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq]
  have e := Real.exp_pos (2*w)
  rw [show 4*w=2*w+2*w by ring,Real.exp_add,Real.exp_neg]
  field_simp

end PlaquetteGap
