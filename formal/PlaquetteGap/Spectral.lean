import PlaquetteGap.Variance

noncomputable section
open Finset
open scoped InnerProductSpace
namespace PlaquetteGap
variable {Ω : Type*} [Fintype Ω]
abbrev Euclid (Ω : Type*) [Fintype Ω] := EuclideanSpace ℝ Ω

def sqrtWeight (p : Ω → ℝ) (hp : ∀ x, 0 < p x) : (Ω → ℝ) ≃ₗ[ℝ] Euclid Ω :=
  (show (Ω → ℝ) ≃ₗ[ℝ] (Ω → ℝ) from {
    toFun := fun f x => Real.sqrt (p x)*f x
    invFun := fun f x => f x / Real.sqrt (p x)
    left_inv := by intro f; funext x; dsimp; field_simp [(Real.sqrt_pos.2 (hp x)).ne']
    right_inv := by intro f; funext x; dsimp; field_simp [(Real.sqrt_pos.2 (hp x)).ne']
    map_add' := by intro f g; funext x; simp [mul_add]
    map_smul' := by intro c f; funext x; simp [mul_left_comm]
  }).trans (WithLp.linearEquiv 2 ℝ (Ω → ℝ)).symm

theorem pair_weight (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (u v : Ω → ℝ) :
    ⟪sqrtWeight p hp u,sqrtWeight p hp v⟫_ℝ = pair p u v := by
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  change (Real.sqrt (p i)*v i)*(Real.sqrt (p i)*u i) = p i*u i*v i
  calc _ = (Real.sqrt (p i))^2*u i*v i := by ring
       _ = _ := by rw [Real.sq_sqrt (hp i).le]

theorem form_lower_of_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hs : T.IsSymmetric) (d : ℝ)
    (he : ∀ v : E, v ≠ 0 → ∀ eig : ℝ, T v = eig • v → d ≤ eig) (x : E) :
    d * ⟪x,x⟫_ℝ ≤ ⟪x,T x⟫_ℝ := by
  let b := hs.eigenvectorBasis rfl
  let l := hs.eigenvalues rfl
  have pos (i) : d ≤ l i := he (b i) (b.orthonormal.ne_zero i) (l i) (hs.apply_eigenvectorBasis rfl i)
  have hh (i) : b.repr (T x) i = l i*b.repr x i := hs.eigenvectorBasis_apply_self_apply rfl x i
  rw [← b.repr.inner_map_map x x,← b.repr.inner_map_map x (T x)]
  simp only [PiLp.inner_apply,Real.inner_apply,mul_sum,hh]
  apply sum_le_sum
  intro i _
  nlinarith only [mul_le_mul_of_nonneg_right (pos i) (sq_nonneg (b.repr x i))]

theorem weighted_spectral_lower (p : Ω → ℝ) (hp : ∀ x, 0 < p x)
    (L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ))
    (hs : ∀ f g, pair p (L f) g = pair p f (L g)) (d : ℝ)
    (he : ∀ f : Ω → ℝ, f ≠ 0 → ∀ eig : ℝ, L f = eig • f → d ≤ eig) (f : Ω → ℝ) :
    d*pair p f f ≤ pair p f (L f) := by
  let e := sqrtWeight p hp
  let T := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have act (u : Ω → ℝ) : T (e u) = e (L u) := by simp [T]
  have symm : T.IsSymmetric := by
    intro x y
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    rw [act,act]
    exact (pair_weight p hp _ _).trans ((hs u v).trans (pair_weight p hp _ _).symm)
  have ev (x : Euclid Ω) (hx : x ≠ 0) (l : ℝ) (hl : T x = l • x) : d ≤ l := by
    obtain ⟨u,rfl⟩ := e.surjective x
    exact he u (fun hh => hx (by rw [hh,map_zero])) l
      (e.injective (by simpa only [act,map_smul] using hl))
  have h := form_lower_of_eigen T symm d ev (e f)
  rwa [act,pair_weight,pair_weight] at h

end PlaquetteGap
