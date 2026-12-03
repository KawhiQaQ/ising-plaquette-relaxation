import PlaquetteGap.Tilt
noncomputable section
open Finset Function
namespace PlaquetteGap
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] [Nonempty S]

def outside (base : S) (i : V) (x : V → S) := update x i base
def coordProb (p : (V → S) → ℝ) (i : V) (x : V → S) (b : S) :=
  p (update x i b) / (∑ b : S, p (update x i b))
def blockMean (p f : (V → S) → ℝ) (i : V) (x : V → S) :=
  ∑ b, coordProb p i x b * f (update x i b)

theorem coordProb_nonneg (p : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (i x b) :
    0 ≤ coordProb p i x b := div_nonneg (hp _).le (sum_nonneg fun _ _ => (hp _).le)
theorem coordProb_sum (p : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (i x) :
    ∑ b, coordProb p i x b = 1 := by
  unfold coordProb
  rw [← sum_div,div_self]
  exact ne_of_gt (Finset.sum_pos (fun _ _ => hp _) univ_nonempty)
theorem coordProb_exp (A : (V → S) → ℝ) (i x b) :
    coordProb (boltzmann A) i x b = boltzmann (fun a => A (update x i a)) b := by
  unfold coordProb boltzmann partition
  rw [← sum_div, div_div_div_cancel_right₀]
  exact ne_of_gt (partition_pos A)
theorem outside_fiber (base : S) (i : V) (x : V → S) :
    fiber (outside base i) (outside base i x) = univ.image (fun b => update x i b) := by
  ext y
  simp only [fiber, mem_filter,mem_univ,true_and,mem_image,exists_true_left]
  constructor
  · intro h
    refine ⟨y i,?_⟩
    funext j
    by_cases hji : j=i
    · subst j; simp
    · have h' := congrFun h j
      simpa [outside,update_of_ne hji] using h'.symm
  · rintro ⟨b,rfl⟩
    simp [outside,update_idem]
theorem sum_outside (base : S) (i : V) (x : V → S) (f : (V → S) → ℝ) :
    (∑ y ∈ fiber (outside base i) (outside base i x), f y) =
      ∑ b, f (update x i b) := by
  rw [outside_fiber,sum_image]
  intro a _ b _ h
  simpa using congrFun h i
theorem refresh_outside (base : S) (p f : (V → S) → ℝ) (i x) :
    refresh p (outside base i) f x = blockMean p f i x := by
  unfold refresh meanAt weightedSum mass blockMean coordProb
  simp only [sum_outside,div_mul_eq_mul_div, ← sum_div]
theorem blockMean_own (p f : (V → S) → ℝ) (i x b) :
    blockMean p f i (update x i b) = blockMean p f i x := by
  simp [blockMean,coordProb,update_idem]

/-- A bound on the change under one arbitrary coordinate replacement. -/
def CoordBound (f : (V → S) → ℝ) (i : V) (a : ℝ) :=
  ∀ x b, |f (update x i b) - f x| ≤ a

/-- Comparison at a different site, using the sharp expectation difference
as the single influence coefficient. -/
theorem blockMean_other (p f : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (i j : V)
    (hij : i ≠ j) (a b c : ℝ) (hc : 0 ≤ c) (hi : CoordBound f i a) (hj : CoordBound f j b)
    (inf : ∀ (x : V → S) (d : S) (g : S → ℝ), (∀ s : S, 0 ≤ g s ∧ g s ≤ 1) →
      |(∑ s, coordProb p i (update x j d) s*g s) - ∑ s,coordProb p i x s*g s| ≤ c) :
    CoordBound (blockMean p f i) j (b+c*a) := by
  intro x d
  let q := coordProb p i (update x j d)
  let q₀ := coordProb p i x
  let g := fun s => f (update x i s)
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image univ g univ_nonempty
  have ha : 0 ≤ a := (abs_nonneg _).trans (hi x z)
  have boundg (s : S) : 0 ≤ g s - g z ∧ g s-g z ≤ a := by
    refine ⟨sub_nonneg.mpr (hz s (mem_univ _)),?_⟩
    have h := hi (update x i z) s
    rw [update_idem] at h
    exact (le_abs_self _).trans h
  have shift : |(∑ s, q s*g s) - ∑ s, q₀ s*g s| ≤ c*a := by
    let g' := fun s => (g s-g z)/a
    have hg : ∀ s, 0 ≤ g' s ∧ g' s ≤ 1 := by
      intro s
      by_cases h : a=0
      · simp [g',h]
      · exact ⟨div_nonneg (boundg s).1 ha, (div_le_one (lt_of_le_of_ne ha (Ne.symm h))).2 (boundg s).2⟩
    have repr (s : S) : g s = a*g' s+ g z := by
      by_cases h : a=0
      · have := boundg s; simp [g',h]; linarith
      · dsimp [g']; field_simp; ring
    have sumrepr (r : S → ℝ) (hs : ∑ s, r s = 1) :
        (∑ s, r s*g s) = a*(∑ s,r s*g' s)+g z := by
      calc
        _ = ∑ s, (a*(r s*g' s)+ r s*g z) := sum_congr rfl fun s _ => by
          rw [repr s]; ring
        _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,hs,one_mul]
    rw [sumrepr q (coordProb_sum p hp _ _),sumrepr q₀ (coordProb_sum p hp _ _)]
    simpa only [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ha,mul_comm c a]
      using (show |a*(∑ s,q s*g' s) + g z - (a*(∑ s,q₀ s*g' s) + g z)| ≤ c*a by
        rw [add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ha,mul_comm c a]
        exact mul_le_mul_of_nonneg_left (inf x d g' hg) ha)
  have first : |blockMean p f i (update x j d) - ∑ s, q s*g s| ≤ b := by
    unfold blockMean
    change |(∑ s, q s*f (update (update x j d) i s)) - ∑ s, q s*g s| ≤ b
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ s, |q s*f (update (update x j d) i s)-q s*g s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, q s*b := sum_le_sum fun s _ => by
        rw [← mul_sub,abs_mul,abs_of_nonneg (coordProb_nonneg p hp i _ s)]
        apply mul_le_mul_of_nonneg_left _ (coordProb_nonneg p hp _ _ _)
        dsimp [g]
        rw [update_comm hij.symm]
        exact hj _ _
      _ = b := by rw [← sum_mul,coordProb_sum p hp,one_mul]
  exact (abs_sub_le _ (∑ s, q s*g s) _).trans (add_le_add first shift)
end PlaquetteGap
