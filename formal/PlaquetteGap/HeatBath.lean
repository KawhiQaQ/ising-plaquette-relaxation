import Mathlib

/-! Conditional refresh on a finite Gibbs space, expressed by its actual transition rule.
    A key records precisely the coordinates left unchanged by the refresh. -/
noncomputable section
open Finset
namespace PlaquetteGap
variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]

def fiber (key : Ω → κ) (b : κ) : Finset Ω := univ.filter (fun x => key x = b)
def mass (p : Ω → ℝ) (key : Ω → κ) (b : κ) : ℝ := ∑ x ∈ fiber key b, p x
def weightedSum (p f : Ω → ℝ) (key : Ω → κ) (b : κ) : ℝ :=
  ∑ x ∈ fiber key b, p x * f x
def meanAt (p f : Ω → ℝ) (key : Ω → κ) (b : κ) : ℝ :=
  weightedSum p f key b / mass p key b
def refresh (p : Ω → ℝ) (key : Ω → κ) (f : Ω → ℝ) (x : Ω) : ℝ :=
  meanAt p f key (key x)
def energy (p : Ω → ℝ) (key : Ω → κ) (f : Ω → ℝ) : ℝ :=
  ∑ x, p x * (f x - refresh p key f x)^2
def residualCost (p f : Ω → ℝ) (key : Ω → κ) (a : κ → ℝ) : ℝ :=
  ∑ x, p x * (f x - a (key x))^2

theorem sum_fibers (key : Ω → κ) (f : Ω → ℝ) :
    (∑ b, ∑ x ∈ fiber key b, f x) = ∑ x, f x := by
  exact Finset.sum_fiberwise Finset.univ key f

omit [Fintype κ] in
theorem mass_pos (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ) (x : Ω) :
    0 < mass p key (key x) := by
  apply Finset.sum_pos
  · exact fun y _ => hp y
  · exact ⟨x, by simp [fiber]⟩

theorem center_fiber (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ) (b : κ) :
    (∑ x ∈ fiber key b, p x * (f x - meanAt p f key b)) = 0 := by
  by_cases he : (fiber key b).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hkey : key x = b := (mem_filter.mp hx).2
    have hm := mass_pos p hp key x
    rw [hkey] at hm
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul]
    change weightedSum p f key b - mass p key b * (weightedSum p f key b / mass p key b) = 0
    field_simp; ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem centered_orthogonal (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ)
    (a : κ → ℝ) :
    (∑ x, p x * (f x - refresh p key f x) * a (key x)) = 0 := by
  rw [← sum_fibers key]
  apply Finset.sum_eq_zero
  intro b _
  calc
    _ = ∑ x ∈ fiber key b, p x * (f x - meanAt p f key b) * a b := by
      apply sum_congr rfl
      intro x hx
      rw [refresh,(mem_filter.mp hx).2]
    _ = 0 := by rw [← sum_mul, center_fiber p f hp, zero_mul]

theorem pythagoras (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ) (a : κ → ℝ) :
    residualCost p f key a = energy p key f +
      ∑ x, p x * (refresh p key f x - a (key x))^2 := by
  have h := centered_orthogonal p f hp key (fun b => 2*(meanAt p f key b - a b))
  unfold residualCost energy
  rw [← add_zero ((∑ x, _) + ∑ x, _), ← h, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  dsimp [refresh]
  ring

theorem energy_le_trial (p f : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ) (a : κ → ℝ) :
    energy p key f ≤ residualCost p f key a := by
  rw [pythagoras p f hp]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _))

theorem energy_comparison (p q f : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ)
    (B : ℝ) (hb : ∀ x, p x ≤ B * q x) :
    energy p key f ≤ B * energy q key f := by
  calc
    _ ≤ residualCost p f key (meanAt q f key) := energy_le_trial p f hp key _
    _ ≤ B * energy q key f := by
      unfold residualCost energy
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      dsimp [refresh]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hb x)
        (sq_nonneg (f x - meanAt q f key (key x)))

theorem refresh_constant_on (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ)
    (a : κ → ℝ) (x : Ω) : refresh p key (fun y => a (key y)) x = a (key x) := by
  have h : weightedSum p (fun y => a (key y)) key (key x) = mass p key (key x) * a (key x) := by
    unfold weightedSum mass
    rw [sum_mul]
    exact sum_congr rfl fun y hy => by dsimp; rw [(mem_filter.mp hy).2]
  simp [refresh,meanAt,h,ne_of_gt (mass_pos p hp key x)]

theorem refresh_idempotent (p : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ)
    (f : Ω → ℝ) : refresh p key (refresh p key f) = refresh p key f := by
  funext x
  exact refresh_constant_on p hp key (meanAt p f key) x

end PlaquetteGap
