import PlaquetteGap.Neighbors
import PlaquetteGap.Poisson
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
def invert (s : SpinState m) : SpinState m := fun i c => !(s i c)
def invertPerm (m : ℕ) : Equiv.Perm (SpinState m) where
  toFun := invert
  invFun := invert
  left_inv s := by funext i c; simp [invert]
  right_inv s := by funext i c; simp [invert]

theorem spin_not (b : Bool) : spin (!b) = -spin b := by cases b <;> norm_num [spin]
theorem potential_invert (J : Couplings m) (K : ℝ) (s : SpinState m) :
    potential J K (invert s) = potential J K s := by
  simp only [potential,localInteraction,externalInteraction,interfaceEnergy,invert,spin_not,
    mul_neg,neg_mul,neg_neg]
def observable (i : Tile m) (c : Corner) (s : SpinState m) := spin (s i c)
theorem spin_expectation (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    expect (gibbs J K) (observable i c) = 0 := by
  let f := fun s => gibbs J K s * observable i c s
  have h := Equiv.sum_comp (invertPerm m) f
  have he (s : SpinState m) : f (invertPerm m s) = - f s := by
    change gibbs J K (invert s) * spin (!(s i c)) = - (gibbs J K s * spin (s i c))
    rw [gibbs,gibbs,potential_invert,spin_not,mul_neg]
  simp_rw [he,sum_neg_distrib] at h
  change ∑ s, f s = 0
  linarith

theorem spin_osc (i j : Tile m) (c : Corner) :
    osc (observable i c) j ≤ if i=j then 2 else 0 := by
  apply osc_le
  intro x b
  by_cases h : i=j
  · subst j; simp only [if_true,observable,update_self]
    cases hb : b c <;> cases h' : x i c <;> norm_num [spin]
  · simp [observable,h,update_of_ne]

theorem influence_nonnegative (w : ℝ) (hn : 0 ≤ w) (i j : Tile m) : 0 ≤ influenceMatrix m w i j := by
  unfold influenceMatrix
  apply mul_nonneg (Nat.cast_nonneg _)
  rw [← exp_ratio_constant]
  apply div_nonneg <;> have h := Real.one_le_exp (show 0 ≤ 4*w by positivity) <;> linarith [Real.exp_pos (4*w)]

/-- The constants in the two bounds are independent of the size, signs and strong coupling. -/
theorem spin_poisson_uniform (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w) < 1) (c : Corner) :
    ∃ u : Tile m → SpinState m → ℝ,
      (∀ i, blockGen (gibbs J K) (u i) = observable i c) ∧
      (∀ i, ∑ j, osc (u i) j ≤ 2/(1-4*Real.tanh (2*w))) ∧
      (∀ j, ∑ i, osc (u i) j ≤ 2/(1-4*Real.tanh (2*w))) := by
  let p := gibbs J K
  let C := influenceMatrix m w
  let r := 4*Real.tanh (2*w)
  have hc : BlockInfluence p C := gibbs_influence J K w hw hn
  have hC : ∀ i j, 0 ≤ C i j := influence_nonnegative w hn
  have row : ∀ i, ∑ j, C i j ≤ r := fun i => (influence_row w i).le
  have col : ∀ j, ∑ i, C i j ≤ r := fun j => (influence_col w j).le
  have ex (i : Tile m) := poisson_exists p (observable i c) (gibbs_pos J K) (gibbs_sum J K)
    C hC hc r hr row (spin_expectation J K i c)
  choose u hu using ex
  refine ⟨u,hu,oscillation_row_column (fun i j => osc (u i) j) C 2 r hr
    (fun i j => osc_nonneg _ _) hC row col ?_⟩
  intro i j
  have hh := osc_recurrence p (u i) (gibbs_pos J K) C hC hc j
  rw [hu] at hh
  exact hh.trans (add_le_add (spin_osc i j c) le_rfl)
end PlaquetteGap.Ising
