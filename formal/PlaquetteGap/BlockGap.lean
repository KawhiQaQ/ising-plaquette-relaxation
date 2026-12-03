import PlaquetteGap.SpinPoisson
import PlaquetteGap.Spectral

noncomputable section
open Finset Function
namespace PlaquetteGap
variable {V S : Type*} [Fintype V] [Fintype S] [DecidableEq V] [DecidableEq S] [Nonempty S]

theorem residual_symm {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (p f g : Ω → ℝ) (hp : ∀ x, 0 < p x) (key : Ω → κ) :
    pair p (fun x => f x-refresh p key f x) g = pair p f (fun x => g x-refresh p key g x) := by
  have comm (a b : Ω → ℝ) : pair p a b = pair p b a := sum_congr rfl fun _ _ => by ring
  rw [residual_pair p f g hp key,comm,← residual_pair p g f hp key,comm]

theorem gen_pair (p f g : (V → S) → ℝ) :
    pair p (augmentedGen p f) g = (∑ i, pair p (fun x => f x-blockMean p f i x) g) +
      expect p f * expect p g := by
  change (∑ x, p x*(blockGen p f x+expect p f)*g x) = _
  simp only [mul_add,add_mul,sum_add_distrib]
  congr 1
  · simp only [blockGen,pair,mul_sum,sum_mul]
    exact sum_comm
  · change _ = expect p f*(∑ x,p x*g x)
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem gen_quad (p f : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (base : S) :
    pair p (augmentedGen p f) f = (∑ i, energy p (outside base i) f) + (expect p f)^2 := by
  rw [gen_pair,pow_two]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [← refresh_outside base]
  rw [residual_pair p f f hp (outside base i)]
  exact sum_congr rfl fun _ _ => by ring

theorem gen_symm (p f g : (V → S) → ℝ) (hp : ∀ x, 0 < p x) :
    pair p (augmentedGen p f) g = pair p f (augmentedGen p g) := by
  have comm (a b : (V → S) → ℝ) : pair p a b = pair p b a := sum_congr rfl fun _ _ => by ring
  rw [comm f,gen_pair,gen_pair,mul_comm (expect p f)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp_rw [← refresh_outside (Classical.arbitrary S)]
  rw [residual_symm p f g hp,comm]

theorem block_eigen_lower (p : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (h1 : ∑ x,p x=1)
    (C : V → V → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hc : BlockInfluence p C)
    (r : ℝ) (hr₀ : 0 ≤ r) (row : ∀ i, ∑ j,C i j ≤ r)
    (f : (V → S) → ℝ) (hf : f ≠ 0) (l : ℝ) (hl : augmentedGen p f = l • f) :
    1-r ≤ l := by
  let base : S := Classical.arbitrary S
  have hvar : 0 < pair p f f := by
    obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by contrapose! hf; ext x; exact hf x
    unfold pair
    simp_rw [mul_assoc,← sq]
    exact sum_pos' (fun i _ => mul_nonneg (hp i).le (sq_nonneg _))
      ⟨x,mem_univ _,mul_pos (hp x) (sq_pos_of_ne_zero hx)⟩
  have hl₀ : 0 ≤ l := by
    have q := gen_quad p f hp base
    rw [hl] at q
    have hp' : pair p (l • f) f = l*pair p f f := by
      simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum]; apply sum_congr rfl; intro x _; ring
    rw [hp'] at q
    have z := sum_nonneg (s := (univ : Finset V)) fun i _ => energy_nonneg p f (fun x => (hp x).le) (outside base i)
    exact nonneg_of_mul_nonneg_left (q.ge.trans' (add_nonneg z (sq_nonneg _))) hvar
  have he (x) : blockGen p f x + expect p f = l*f x := congrFun hl x
  let D := ∑ i, osc f i
  have dn : 0 ≤ D := sum_nonneg fun i _ => osc_nonneg f i
  by_cases hD : D=0
  · have hz (i : V) : osc f i = 0 := le_antisymm
        ((single_le_sum (fun j _ => osc_nonneg f j) (mem_univ i)).trans_eq hD) (osc_nonneg _ _)
    let x₀ : V → S := fun _ => base
    have H : f = fun _ => f x₀ := funext fun x => eq_of_osc_zero f hz x x₀
    have hgen := (congrArg (blockGen p) H).trans (blockGen_const p hp _)
    have hm : expect p f = f x₀ := (congrArg (expect p) H).trans (by simp [expect,← sum_mul,h1])
    have hn : f x₀ ≠ 0 := fun h => hf (H.trans (by rw [h]; rfl))
    have hx := he x₀
    rw [hgen,hm] at hx
    change 0 + f x₀ = l*f x₀ at hx
    have : (l-1)*f x₀=0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hn
    linarith
  · have hosc (i : V) : osc (blockGen p f) i ≤ l*osc f i := by
      apply osc_le; intro x a
      rw [show blockGen p f (update x i a)-blockGen p f x = l*(f (update x i a)-f x)
        by linarith only [he (update x i a),he x],abs_mul,abs_of_nonneg hl₀]
      exact mul_le_mul_of_nonneg_left (osc_bounds f i x a) hl₀
    have hsum := sum_le_sum (s := univ) fun j _ =>
      (osc_recurrence p f hp C hC hc j).trans (add_le_add (hosc j) le_rfl)
    rw [sum_add_distrib,← mul_sum,sum_comm (f := fun j i => osc f i*C i j)] at hsum
    have z : (∑ i,∑ j,osc f i*C i j) ≤ D*r := by
      change _ ≤ (∑ i,osc f i)*r
      rw [sum_mul]; simp_rw [← mul_sum]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (osc_nonneg _ _)
    change D ≤ l*D + _ at hsum
    have dp : 0 < D := lt_of_le_of_ne dn (Ne.symm hD)
    by_contra! h
    have ht := mul_neg_of_neg_of_pos (show l-(1-r)<0 by linarith) dp
    nlinarith only [hsum,z,ht]

theorem block_gap (p : (V → S) → ℝ) (hp : ∀ x, 0 < p x) (h1 : ∑ x,p x=1)
    (C : V → V → ℝ) (hC : ∀ i j, 0 ≤ C i j) (hc : BlockInfluence p C)
    (r : ℝ) (hr₀ : 0 ≤ r) (row : ∀ i, ∑ j,C i j ≤ r) (base : S)
    (f : (V → S) → ℝ) (h0 : expect p f=0) :
    (1-r)*pair p f f ≤ ∑ i, energy p (outside base i) f := by
  have h := weighted_spectral_lower p hp (augmentedGen p) (fun a b => gen_symm p a b hp) (1-r)
    (block_eigen_lower p hp h1 C hC hc r hr₀ row) f
  rw [← gen_symm p f f hp,gen_quad p f hp base,h0] at h
  simpa using h
end PlaquetteGap
