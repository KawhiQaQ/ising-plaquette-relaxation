import PlaquetteGap.Influence
import PlaquetteGap.HeatBath
noncomputable section
open Finset
namespace PlaquetteGap
variable {ι : Type*} [Fintype ι] [Nonempty ι]
def partition (A : ι → ℝ) := ∑ i, Real.exp (A i)
def boltzmann (A : ι → ℝ) (i : ι) := Real.exp (A i) / partition A
theorem partition_pos (A : ι → ℝ) : 0 < partition A :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
theorem boltzmann_pos (A : ι → ℝ) (i : ι) : 0 < boltzmann A i :=
  div_pos (Real.exp_pos _) (partition_pos _)
theorem boltzmann_sum (A : ι → ℝ) : ∑ i, boltzmann A i = 1 := by
  unfold boltzmann
  rw [← sum_div]
  exact div_self (partition_pos A).ne'
theorem boltzmann_add_const (A : ι → ℝ) (b : ℝ) :
    boltzmann (fun i => A i + b) = boltzmann A := by
  funext i
  simp only [boltzmann,partition,Real.exp_add, ← sum_mul]
  field_simp [Real.exp_ne_zero]
theorem normalized_ratio (A B : ι → ℝ) (t : ℝ)
    (h : ∀ i j, A i-B i-(A j-B j) ≤ 2*t) (i j : ι) :
    boltzmann A i * boltzmann B j ≤ Real.exp t ^ 2 * (boltzmann B i * boltzmann A j) := by
  have he : Real.exp (A i + B j) ≤ Real.exp (t+t+B i+A j) :=
    Real.exp_le_exp.mpr (by linarith [h i j])
  simp only [Real.exp_add] at he
  have hp := partition_pos A
  have hq := partition_pos B
  unfold boltzmann
  field_simp
  nlinarith only [he]

theorem bounded_tilt_influence (A B f : ι → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (h : ∀ i j, A i - B i - (A j - B j) ≤ 8*w) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    (∑ i, boltzmann A i * f i) - (∑ i, boltzmann B i * f i) ≤ Real.tanh (2*w) := by
  rw [← exp_ratio_constant]
  apply expect_le_of_crossRatio
  · exact Real.one_le_exp (by positivity)
  · exact fun i => (boltzmann_pos A i).le
  · exact fun i => (boltzmann_pos B i).le
  · exact boltzmann_sum A
  · exact boltzmann_sum B
  · exact hf
  · apply normalized_ratio
    intro i j
    linarith [h i j]

theorem tilt_bounds (A V : ι → ℝ) (k : ℝ) (h : ∀ i, |V i| ≤ k) (i : ι) :
    (partition A / partition (fun j => A j+V j) * Real.exp (-k)) * boltzmann A i
      ≤ boltzmann (fun j => A j+V j) i ∧
    boltzmann (fun j => A j+V j) i ≤
      (partition A / partition (fun j => A j+V j) * Real.exp k) * boltzmann A i := by
  have hA := partition_pos A
  have hAV := partition_pos (fun j => A j+V j)
  have hx := Real.exp_pos (A i)
  have h₁ := Real.exp_le_exp.mpr (abs_le.mp (h i)).1
  have h₂ := Real.exp_le_exp.mpr (abs_le.mp (h i)).2
  unfold boltzmann
  rw [Real.exp_add]
  constructor <;> (field_simp; nlinarith [mul_le_mul_of_nonneg_left h₁ hx.le,
    mul_le_mul_of_nonneg_left h₂ hx.le])

/-- Conditional Poincaré comparison for a tilted finite law. Both Dirichlet and
variance forms are computed from the probability mass functions, not postulated. -/
theorem tilted_poincare {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    (A V f : ι → ℝ) (key : α → ι → κ) (d k : ℝ) (hd : 0 ≤ d)
    (hV : ∀ i, |V i| ≤ k)
    (localBound : ∀ u : ι → ℝ, d * energy (boltzmann A) (fun _ => ()) u ≤
        ∑ i, energy (boltzmann A) (key i) u) :
    Real.exp (-2*k) * d * energy (boltzmann (fun j => A j+V j)) (fun _ => ()) f ≤
      ∑ i, energy (boltzmann (fun j => A j+V j)) (key i) f := by
  let p := boltzmann A
  let q := boltzmann (fun j => A j+V j)
  let r := partition A / partition (fun j => A j+V j)
  let lo := r*Real.exp (-k)
  let hi := r*Real.exp k
  have hr : 0 < r := div_pos (partition_pos _) (partition_pos _)
  have hl : 0 < lo := mul_pos hr (Real.exp_pos _)
  have hupper : ∀ i, q i ≤ hi*p i := fun i => (tilt_bounds A V k hV i).2
  have hlower : ∀ i, p i ≤ lo⁻¹*q i := by
    intro i
    rw [inv_mul_eq_div, le_div_iff₀ hl, mul_comm]
    exact (tilt_bounds A V k hV i).1
  have diag := energy_comparison q p f (fun i => boltzmann_pos _ i) (fun _ => ()) hi hupper
  have sumLo : lo * (∑ i, energy p (key i) f) ≤ ∑ i, energy q (key i) f := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have hE := energy_comparison p q f (boltzmann_pos A) (key i) lo⁻¹ hlower
    rwa [inv_mul_eq_div, le_div_iff₀ hl, mul_comm] at hE
  have balance : Real.exp (-2*k) * hi = lo := by
    dsimp [hi,lo]
    rw [mul_left_comm, ← Real.exp_add]
    ring_nf
  calc
    _ ≤ Real.exp (-2*k)*d*(hi*energy p (fun _ => ()) f) :=
      mul_le_mul_of_nonneg_left diag (mul_nonneg (Real.exp_pos _).le hd)
    _ = lo*(d*energy p (fun _ => ()) f) := by rw [← balance]; ring
    _ ≤ lo*∑ i, energy p (key i) f := mul_le_mul_of_nonneg_left (localBound f) hl.le
    _ ≤ _ := sumLo
end PlaquetteGap
