import PlaquetteGap.Coordinate
import PlaquetteGap.Density
noncomputable section
open Finset Function
namespace PlaquetteGap
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] [Nonempty S]

def osc (f : (V → S) → ℝ) (i : V) : ℝ :=
  univ.sup' univ_nonempty (fun z : (V → S) × S => |f (update z.1 i z.2)-f z.1|)

theorem osc_bounds (f : (V → S) → ℝ) (i : V) : CoordBound f i (osc f i) :=
  fun x b => le_sup' (fun z : (V → S) × S => |f (update z.1 i z.2)-f z.1|) (mem_univ (x,b))
theorem osc_nonneg (f : (V → S) → ℝ) (i : V) : 0 ≤ osc f i :=
  (abs_nonneg _).trans (osc_bounds f i (fun _ => Classical.arbitrary S) (Classical.arbitrary S))
theorem osc_le (f : (V → S) → ℝ) (i : V) {a : ℝ} (h : CoordBound f i a) : osc f i ≤ a :=
  Finset.sup'_le _ _ fun z _ => h z.1 z.2
theorem osc_attain (f : (V → S) → ℝ) (i : V) : ∃ x b, osc f i = |f (update x i b)-f x| := by
  obtain ⟨⟨x,b⟩,_,h⟩ := Finset.exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun z : (V → S) × S => |f (update z.1 i z.2)-f z.1|)
  exact ⟨x,b,h⟩

def BlockInfluence (p : (V → S) → ℝ) (C : V → V → ℝ) :=
  ∀ (i j : V), i ≠ j → ∀ (x : V → S) (b : S) (f : S → ℝ),
    (∀ s, 0 ≤ f s ∧ f s ≤ 1) →
    |(∑ s, coordProb p i (update x j b) s * f s) - ∑ s,coordProb p i x s * f s| ≤ C i j
def blockGen (p f : (V → S) → ℝ) (x : V → S) :=
  ∑ i, (f x - blockMean p f i x)

theorem osc_recurrence (p f : (V → S) → ℝ) (hp : ∀ x, 0 < p x)
    (C : V → V → ℝ) (hn : ∀ i j, 0 ≤ C i j) (hc : BlockInfluence p C) (j : V) :
    osc f j ≤ osc (blockGen p f) j + ∑ i, osc f i*C i j := by
  obtain ⟨x,b,hm⟩ := osc_attain f j
  let y := update x j b
  have diff : (Fintype.card V : ℝ)*(f y-f x) =
      (blockGen p f y - blockGen p f x) + ∑ i, (blockMean p f i y-blockMean p f i x) := by
    simp [blockGen,sum_sub_distrib]; ring
  have hsum : (∑ i, |blockMean p f i y-blockMean p f i x|) ≤
      ∑ i, (osc f j - (if i=j then osc f j else 0) + osc f i*C i j) := by
    apply sum_le_sum
    intro i _
    by_cases h : i=j
    · subst i; simp [y,blockMean_own,mul_nonneg (osc_nonneg _ _) (hn _ _)]
    · simpa [h, mul_comm (C i j)] using blockMean_other p f hp i j h
        (osc f i) (osc f j) (C i j) (hn i j) (osc_bounds f i) (osc_bounds f j) (hc i j h) x b
  have z : (Fintype.card V : ℝ)*osc f j ≤ osc (blockGen p f) j +
      ∑ i, (osc f j - (if i=j then osc f j else 0) + osc f i*C i j) := by
    calc
      _ = |(Fintype.card V : ℝ)*(f y-f x)| := by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),hm]
      _ ≤ _ := by
        rw [diff]
        exact (abs_add_le ..).trans (add_le_add (osc_bounds (blockGen p f) j x b)
          ((abs_sum_le_sum_abs _ _).trans hsum))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true] at z
  linarith

theorem eq_of_osc_zero (f : (V → S) → ℝ) (hz : ∀ i, osc f i = 0) (x y : V → S) :
    f x = f y := by
  classical
  have hu (s : V → S) (i : V) (b : S) : f (update s i b) = f s := by
    have h := osc_bounds f i s b
    rw [hz,abs_nonpos_iff,sub_eq_zero] at h
    exact h
  have step (a : Finset V) : f (fun i => if i ∈ a then x i else y i) = f y := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i a hi ih =>
      rw [← ih]
      have he : (fun j => if j ∈ insert i a then x j else y j) =
          update (fun j => if j ∈ a then x j else y j) i (x i) := by
        funext j
        by_cases h : j=i
        · subst j; simp
        · simp [h,update_of_ne h]
      rw [he,hu]
  simpa using step univ

theorem invariant_constant (p f : (V → S) → ℝ) (hp : ∀ x, 0 < p x)
    (C : V → V → ℝ) (hn : ∀ i j, 0 ≤ C i j) (hc : BlockInfluence p C)
    (r : ℝ) (hr : r < 1) (row : ∀ i, ∑ j, C i j ≤ r)
    (hconst : ∀ j, osc (blockGen p f) j = 0) (x y : V → S) : f x=f y := by
  apply eq_of_osc_zero
  have hs := sum_le_sum (s := univ) fun j _ => osc_recurrence p f hp C hn hc j
  simp only [hconst,zero_add] at hs
  rw [sum_comm] at hs
  have hk : (∑ i, ∑ j, osc f i*C i j) ≤ (∑ i, osc f i)*r := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (row i) (osc_nonneg f i)
  have sn : 0 ≤ ∑ i, osc f i := sum_nonneg fun i _ => osc_nonneg f i
  have zero : ∑ i, osc f i = 0 := by nlinarith [hs.trans hk]
  exact fun i => le_antisymm ((single_le_sum (fun j _ => osc_nonneg f j) (mem_univ i)).trans_eq zero)
    (osc_nonneg f i)
end PlaquetteGap
