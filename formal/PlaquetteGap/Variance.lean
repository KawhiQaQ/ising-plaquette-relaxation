import PlaquetteGap.HeatBath
noncomputable section
open Finset
namespace PlaquetteGap
variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
def pair (p u v : Ω → ℝ) : ℝ := ∑ x, p x * u x * v x

theorem weighted_cauchy (p u v : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) :
    |pair p u v| ≤ Real.sqrt (∑ i, p i * (u i)^2) * Real.sqrt (∑ i, p i * (v i)^2) := by
  have hm (a b : Ω → ℝ) : (∑ i, (Real.sqrt (p i)*a i)*(Real.sqrt (p i)*b i)) =
      pair p a b := by
    apply sum_congr rfl
    intro i _
    calc (Real.sqrt (p i)*a i)*(Real.sqrt (p i)*b i) =
        (Real.sqrt (p i)*Real.sqrt (p i))*a i*b i := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hp i)]
  have hsq (a : Ω → ℝ) : (∑ i, (Real.sqrt (p i)*a i)^2) = ∑ i, p i*(a i)^2 := by
    simp_rw [mul_pow,Real.sq_sqrt (hp _)]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (p i)*u i)
    (fun i => Real.sqrt (p i)*v i)
  rw [hm,hsq,hsq] at h
  rw [← Real.sqrt_mul (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)),
    ← Real.sqrt_sq_eq_abs (pair p u v)]
  exact Real.sqrt_le_sqrt h

theorem residual_pair (p u v : Ω → ℝ) (hp : ∀ i, 0 < p i) (key : Ω → α) :
    pair p (fun x => u x - refresh p key u x) v =
    pair p (fun x => u x - refresh p key u x) (fun x => v x-refresh p key v x) := by
  unfold pair
  have h := centered_orthogonal p u hp key (meanAt p v key)
  change (∑ x, p x * (u x - refresh p key u x) * refresh p key v x) = 0 at h
  simp only [mul_sub,sum_sub_distrib] at h ⊢
  linarith

theorem residual_cov_le (p u v : Ω → ℝ) (hp : ∀ i, 0 < p i) (key : Ω → α) :
    |pair p (fun x => u x-refresh p key u x) v| ≤
      Real.sqrt (energy p key u) * Real.sqrt (energy p key v) := by
  rw [residual_pair p u v hp key]
  exact weighted_cauchy _ _ _ (fun i => (hp i).le)

theorem energy_nonneg (p u : Ω → ℝ) (hp : ∀ i, 0 ≤ p i) (key : Ω → α) :
    0 ≤ energy p key u :=
  sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)

theorem energy_refinement (p f : Ω → ℝ) (hp : ∀ i, 0 < p i) (fine : Ω → α)
    (coarse : Ω → β) (forget : α → β) (h : ∀ i, forget (fine i) = coarse i) :
    energy p fine f ≤ energy p coarse f := by
  simpa [residualCost,h,energy,refresh] using
    energy_le_trial p f hp fine (fun a => meanAt p f coarse (forget a))

theorem energy_from_range [Nonempty Ω] (p u : Ω → ℝ) (hp : ∀ i, 0 < p i)
    (hn : ∑ i, p i = 1) (key : Ω → α) (c : ℝ) (hc : 0 ≤ c)
    (osc : ∀ x y, key x = key y → |u x-u y| ≤ c) : energy p key u ≤ c^2 := by
  classical
  let witness (a : α) : Ω := if h : ∃ x, key x = a then h.choose else Classical.arbitrary Ω
  have hw (x : Ω) : key (witness (key x)) = key x := by
    have he : ∃ y, key y = key x := ⟨x,rfl⟩
    simpa [witness,he] using he.choose_spec
  refine (energy_le_trial p u hp key (fun a => u (witness a))).trans ?_
  calc
    _ ≤ ∑ x, p x*c^2 := by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hp x).le
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hc).2 (osc x _ (hw x).symm)
    _ = _ := by rw [← sum_mul,hn,one_mul]

end PlaquetteGap
