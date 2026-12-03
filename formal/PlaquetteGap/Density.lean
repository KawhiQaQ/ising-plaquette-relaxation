import PlaquetteGap.Variance
noncomputable section
open Finset
namespace PlaquetteGap
variable {V Ω κ : Type*} [Fintype V] [Fintype Ω] [Fintype κ] [DecidableEq κ]

/-- The two-sided Schur estimate for the spatial average. -/
theorem spatial_schur (a : V → V → ℝ) (d : V → ℝ) (C : ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hC : 0 ≤ C)
    (row : ∀ i, ∑ j, a i j ≤ C) (col : ∀ j, ∑ i, a i j ≤ C) :
    (∑ i, (∑ j, a i j*d j)^2) ≤ C^2 * ∑ j, (d j)^2 := by
  have rowbound (i : V) : (∑ j, a i j*d j)^2 ≤ C*(∑ j, a i j*(d j)^2) := by
    have h := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt (a i j))
      (fun j => Real.sqrt (a i j)*d j)
    simp only [← mul_assoc,Real.mul_self_sqrt (ha _ _),mul_pow,Real.sq_sqrt (ha _ _)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (row i)
      (sum_nonneg fun j _ => mul_nonneg (ha i j) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, C*(∑ j, a i j*(d j)^2) := sum_le_sum fun i _ => rowbound i
    _ = C*(∑ j, (∑ i, a i j)*(d j)^2) := by
      rw [← mul_sum, sum_comm]; simp_rw [sum_mul]
    _ ≤ C*(∑ j, C*(d j)^2) := mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (col j) (sq_nonneg _)) hC
    _ = _ := by rw [← mul_sum]; ring

/-- Derive the localized dual bound directly by pairing the block Poisson equation
with the test observable. No inverses of the individual block generators are used. -/
theorem localized_pair_bound (p h u k : Ω → ℝ) (hp : ∀ x, 0 < p x)
    (key : V → Ω → κ) (a d : V → ℝ) (E : ℝ)
    (poisson : ∀ x, h x = ∑ v, (u x - refresh p (key v) u x))
    (hu : ∀ v, Real.sqrt (energy p (key v) u) ≤ a v)
    (hk : ∀ v, Real.sqrt (energy p (key v) k) ≤ d v * Real.sqrt E) :
    |pair p h k| ≤ (∑ v, a v*d v)*Real.sqrt E := by
  have split : pair p h k = ∑ v, pair p (fun x => u x-refresh p (key v) u x) k := by
    unfold pair
    simp_rw [poisson, mul_sum, sum_mul]
    exact sum_comm
  rw [split, sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro v _
  calc
    _ ≤ _ := residual_cov_le p u k hp (key v)
    _ ≤ a v*(d v*Real.sqrt E) := mul_le_mul (hu v) (hk v)
      (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans (hu v))
    _ = _ := by ring

/-- If A records the oscillations of block Poisson solutions, their recurrence
bounds both row and column sums without constructing an infinite Neumann series. -/
theorem oscillation_row_column [Nonempty V] [DecidableEq V]
    (A C : V → V → ℝ) (b r : ℝ) (hr : r < 1)
    (hA : ∀ i j, 0 ≤ A i j) (hC : ∀ i j, 0 ≤ C i j)
    (row : ∀ i, ∑ j, C i j ≤ r) (col : ∀ j, ∑ i, C i j ≤ r)
    (rec : ∀ i j, A i j ≤ (if i=j then b else 0) + ∑ k, A i k*C k j) :
    (∀ i, ∑ j, A i j ≤ b/(1-r)) ∧ (∀ j, ∑ i, A i j ≤ b/(1-r)) := by
  have pos : 0 < 1-r := by linarith
  constructor
  · intro i
    have h := sum_le_sum (s := univ) fun j _ => rec i j
    rw [sum_add_distrib, sum_comm (f := fun j k => A i k*C k j)] at h
    simp only [sum_ite_eq, mem_univ, if_true, ← mul_sum] at h
    have hx : (∑ k, A i k*(∑ j, C k j)) ≤ (∑ k, A i k)*r := by
      rw [sum_mul]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (row k) (hA i k)
    apply (le_div_iff₀ pos).2
    linarith
  · obtain ⟨j,_,hj⟩ := Finset.exists_max_image univ (fun j => ∑ i, A i j) univ_nonempty
    have h := sum_le_sum (s := univ) fun i _ => rec i j
    rw [sum_add_distrib,sum_comm (f := fun i k => A i k*C k j)] at h
    simp only [sum_ite_eq',mem_univ,if_true, ← sum_mul] at h
    have hle : (∑ k, (∑ i, A i k)*C k j) ≤ (∑ i, A i j)*r := by
      calc
        _ ≤ ∑ k, (∑ i, A i j)*C k j := sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_right (hj k (mem_univ _)) (hC k j)
        _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (col j)
                      (sum_nonneg fun i _ => hA i j)
    intro v
    apply (hj v (mem_univ _)).trans
    apply (le_div_iff₀ pos).2
    linarith
end PlaquetteGap
