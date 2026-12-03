import PlaquetteGap.Spectral
noncomputable section
open Finset
open scoped InnerProductSpace
namespace PlaquetteGap
theorem finite_resolvent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E) (hs : T.IsSymmetric)
    (he : ∀ v : E, v ≠ 0 → ∀ a : ℝ, T v=a • v → 0 ≤ a ∧ a < 1) (h : E) :
    ∃ u : E, u-T u=h ∧ HasSum (fun n : ℕ => ⟪h,T^[n] h⟫_ℝ) ⟪h,u⟫_ℝ := by
  let b := hs.eigenvectorBasis rfl
  let a := hs.eigenvalues rfl
  have ha (i) := he (b i) (b.orthonormal.ne_zero i) (a i) (hs.apply_eigenvectorBasis rfl i)
  have hr (v : E) (i) : b.repr (T v) i = a i*b.repr v i := hs.eigenvectorBasis_apply_self_apply rfl v i
  let U : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := WithLp.toLp 2 fun i => b.repr h i/(1-a i)
  let u := b.repr.symm U
  have hu (i) : b.repr u i = b.repr h i/(1-a i) := by simp [u,U]
  refine ⟨u,?_,?_⟩
  · apply b.repr.injective
    ext i
    simp only [map_sub,PiLp.sub_apply,hr,hu]
    field_simp [ne_of_gt (sub_pos.mpr (ha i).2)]
  · have power (n : ℕ) (i) : b.repr (T^[n] h) i = (a i)^n*b.repr h i := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',hr,ih,pow_succ]; ring
    have geom (i) : HasSum (fun n : ℕ => (a i)^n*(b.repr h i)^2)
        (b.repr h i/(1-a i)*b.repr h i) := by
      convert (hasSum_geometric_of_lt_one (ha i).1 (ha i).2).mul_right ((b.repr h i)^2) using 1
      ring
    have hsum := hasSum_sum (s := (univ : Finset (Fin (Module.finrank ℝ E)))) (fun i _ => geom i)
    convert hsum using 1
    · funext n
      rw [← b.repr.inner_map_map h (T^[n] h),PiLp.inner_apply]
      apply sum_congr rfl
      intro i _
      rw [Real.inner_apply,power]; ring
    · rw [← b.repr.inner_map_map h u,PiLp.inner_apply]
      exact sum_congr rfl fun i _ => by simp only [Real.inner_apply,hu]; ring

theorem weighted_resolvent {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ x, 0 < p x)
    (L : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (hs : ∀ f g,pair p (L f) g=pair p f (L g))
    (he : ∀ v : Ω → ℝ, v ≠ 0 → ∀ a : ℝ, L v=a • v → 0 ≤ a ∧ a<1) (h : Ω → ℝ) :
    ∃ u : Ω → ℝ, u-L u=h ∧ HasSum (fun n : ℕ => pair p h (L^[n] h)) (pair p h u) := by
  let e := sqrtWeight p hp
  let T := e.toLinearMap.comp (L.comp e.symm.toLinearMap)
  have act (u : Ω → ℝ) : T (e u)=e (L u) := by simp [T]
  have symm : T.IsSymmetric := by
    intro x y
    obtain ⟨f,rfl⟩ := e.surjective x
    obtain ⟨g,rfl⟩ := e.surjective y
    rw [act,act]
    exact (pair_weight p hp _ _).trans ((hs f g).trans (pair_weight p hp _ _).symm)
  have ev (x : Euclid Ω) (hx : x ≠ 0) (l : ℝ) (hl : T x=l • x) : 0 ≤ l ∧ l<1 := by
    obtain ⟨u,rfl⟩ := e.surjective x
    exact he u (fun hh => hx (by rw [hh,map_zero])) l (e.injective (by simpa only [act,map_smul] using hl))
  obtain ⟨u,hu,hsum⟩ := finite_resolvent T symm ev (e h)
  obtain ⟨v,rfl⟩ := e.surjective u
  have hpwr (n : ℕ) : T^[n] (e h)=e (L^[n] h) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' L,ih,act]
  refine ⟨v,e.injective (by simpa only [map_sub,act] using hu),?_⟩
  simpa only [hpwr,e,pair_weight] using hsum
end PlaquetteGap
