import PlaquetteGap.ExactGap
import PlaquetteGap.SamplingCorollaries
import PlaquetteGap.TargetedSweep

/-! The main theorem starts from the Gibbs mass function of the finite
torus and the two actual conditional refreshes. The continuous-time gap is
the unit-rate Dirichlet Rayleigh quotient. The checkerboard gap is one minus
the squared centered sweep norm. Spin IAT uses the stationary series. -/
noncomputable section
namespace PlaquetteGap.Ising
theorem paper_theorem (W : ℝ) (hW : 0≤W) (hρ : 4*Real.tanh (2*W)<1) :
    ∃ lo hi : ℝ, 0<lo ∧ 0<hi ∧ ∀ (m : ℕ) [NeZero m] (J : Couplings m) (K : ℝ),
      0≤K → WeakBound J W →
      comparable lo hi (continuousGap J K)⁻¹ (Real.exp (activation J K)) ∧
      comparable lo hi (checkerboardGap J K)⁻¹ (Real.exp (activation J K)) ∧
      comparable lo hi (averageIAT J K) (1+fraction J*Real.exp (4*K)) ∧
      (∀ (i : Tile m) (c : Corner),unfrustrated J i=true →
        comparable lo hi (spinIAT J K (i,c)) (Real.exp (4*K))) ∧
      (noWeak J →
        (checkerboardGap J K=if hasEven J then 1-zK K else 1-zK K/2) ∧
        averageIAT J K=(2+zK K)/(2-zK K)+2*fraction J*(zK K)^2/((2-zK K)*(1-zK K))) := by
  obtain ⟨lo,hi,hl,hh,H⟩ := connected_main W hW hρ
  refine ⟨lo,hi,hl,hh,?_⟩
  intro m _ J K hK hw
  obtain ⟨ct,sw,av,ind⟩ := H m J K hK hw
  refine ⟨ct,sw,av,ind,fun h => ⟨?_,exact_mean_IAT J K h⟩⟩
  rw [exact_checkerboard_gap J K h]
  cases he : hasEven J <;> simp [largestMode,he]
end PlaquetteGap.Ising
