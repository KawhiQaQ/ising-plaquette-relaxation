import PlaquetteGap.Oscillation
noncomputable section
open Finset Function
namespace PlaquetteGap
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] [Nonempty S]
def expect (p f : (V → S) → ℝ) := ∑ x, p x*f x

theorem expect_blockGen (p f : (V → S) → ℝ) (hp : ∀ x, 0 < p x) : expect p (blockGen p f) = 0 := by
  simp only [expect,blockGen,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  have h := centered_orthogonal p f hp (outside (Classical.arbitrary S) i) (fun _ => 1)
  simpa only [mul_one,refresh_outside] using h

theorem blockGen_const (p : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (c : ℝ) :
    blockGen p (fun _ => c) = 0 := by
  funext x
  simp [blockGen,blockMean,← sum_mul,coordProb_sum p hp]

def augmentedGen (p : (V → S) → ℝ) : ((V → S) → ℝ) →ₗ[ℝ] ((V → S) → ℝ) where
  toFun f x := blockGen p f x + expect p f
  map_add' f g := by
    ext x
    simp only [blockGen,blockMean,expect,Pi.add_apply,mul_add,sum_add_distrib]
    simp only [sum_sub_distrib,sum_add_distrib,sum_const]
    ring
  map_smul' c f := by
    ext x
    simp only [blockGen,blockMean,expect,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ c,← mul_sum,← mul_sub]
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_sub,mul_add]
    ring

theorem poisson_exists (p h : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (hnorm : ∑ x, p x = 1)
    (C : V → V → ℝ) (hn : ∀ i j, 0 ≤ C i j) (hc : BlockInfluence p C)
    (r : ℝ) (hr : r < 1) (row : ∀ i, ∑ j, C i j ≤ r) (h0 : expect p h = 0) :
    ∃ u, blockGen p u = h := by
  have inject : Injective (augmentedGen p) := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    have he (x : V → S) : blockGen p f x + expect p f = 0 := congrFun hf x
    have hcst : ∀ j, osc (blockGen p f) j = 0 := by
      intro j
      apply le_antisymm _ (osc_nonneg _ _)
      apply osc_le
      intro x b
      have hh := he (update x j b)
      simp [show blockGen p f (update x j b) = blockGen p f x by linarith [he x]]
    let x₀ : V → S := fun _ => Classical.arbitrary S
    have hconst : f = fun _ => f x₀ := funext fun x =>
      invariant_constant p f hp C hn hc r hr row hcst x x₀
    have hgen : blockGen p f = 0 := (congrArg (blockGen p) hconst).trans (blockGen_const p hp _)
    have hmean : expect p f = f x₀ := by
      calc
        _ = expect p (fun _ => f x₀) := congrArg (expect p) hconst
        _ = f x₀ := by simp [expect,← sum_mul,hnorm]
    have hzero := he x₀
    rw [hgen,hmean] at hzero
    simpa using hconst.trans (show (fun _ : V → S => f x₀) = 0 by
      funext x; simpa using hzero)
  obtain ⟨u,hu⟩ := (LinearMap.surjective_of_injective inject) h
  have he (x : V → S) : blockGen p u x + expect p u = h x := congrFun hu x
  have hmean : expect p h = expect p (blockGen p u) + expect p u := by
    unfold expect
    simp_rw [← he,mul_add,sum_add_distrib,← sum_mul,hnorm,one_mul]
    rfl
  rw [h0,expect_blockGen p u hp,zero_add] at hmean
  exact ⟨u,funext fun x => by simpa [← hmean] using he x⟩

theorem block_energy_le_osc (p u : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (hnorm : ∑ x, p x=1)
    (base : S) (i : V) : energy p (outside base i) u ≤ (osc u i)^2 := by
  apply energy_from_range p u hp hnorm _ _ (osc_nonneg _ _)
  intro x y he
  have hx : update y i (x i) = x := by
    funext j
    by_cases hj : j=i
    · subst j; simp
    · have h := congrFun he j
      simpa only [outside,update_of_ne hj] using h.symm
  simpa [hx] using osc_bounds u i y (x i)
end PlaquetteGap
