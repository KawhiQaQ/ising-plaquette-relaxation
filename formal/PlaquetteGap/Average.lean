import PlaquetteGap.IATBounds
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

theorem indicator_mean (J : Couplings m) :
    (∑ i : Tile m, if unfrustrated J i then (1:ℝ) else 0) =
      (Fintype.card (Tile m) : ℝ)*fraction J := by
  unfold fraction
  have nz : (Fintype.card (Tile m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel₀ _ nz] <;> simp

private theorem average_bounds_of_sums (F : Site m → ℝ) (lo hi : ℝ)
    (lower : ∀ c : Corner, (Fintype.card (Tile m) : ℝ)*lo ≤ ∑ i : Tile m,F (i,c))
    (upper : ∀ c : Corner, (∑ i : Tile m,F (i,c)) ≤ (Fintype.card (Tile m) : ℝ)*hi) :
    lo ≤ (∑ z,F z)/Fintype.card (Site m) ∧ (∑ z,F z)/Fintype.card (Site m) ≤ hi := by
  have hn : 0 < (Fintype.card (Site m) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Site m) : ℝ) = (Fintype.card (Corner) : ℝ)*(Fintype.card (Tile m) : ℝ) := by
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm]
  rw [Fintype.sum_prod_type F,sum_comm,le_div_iff₀ hn,div_le_iff₀ hn,hcard]
  constructor
  · have h := sum_le_sum (s := univ) fun c _ => lower c
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    linarith only [h]
  · have h := sum_le_sum (s := univ) fun c _ => upper c
    simp only [sum_const,card_univ,nsmul_eq_mul] at h
    linarith only [h]

/-- Two-sided density law with explicit constants uniform in the size,
signs, placement, weak bonds and the strong coupling. -/
theorem average_IAT_bounds (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w)<1) :
    (Real.exp (-(16*w))/128)*(1+fraction J*Real.exp (4*K)) ≤ averageIAT J K ∧
    averageIAT J K ≤ (8192*(spread w)^2*Real.exp (16*w))*(1+fraction J*Real.exp (4*K)) := by
  let M := (Fintype.card (Tile m) : ℝ)
  let b := Real.exp (-(16*w))/64
  let X := Real.exp (4*K)
  let t := fun i => if unfrustrated J i then (1:ℝ) else 0
  have ht : ∑ i,t i=M*fraction J := indicator_mean J
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hb₁ : b ≤ 1 := by
    have h := Real.exp_le_one_iff.mpr (show -(16*w)≤0 by linarith)
    dsimp [b]; linarith
  have h0 : 0 ≤ M := Nat.cast_nonneg _
  apply average_bounds_of_sums (spinIAT J K)
  · intro c
    have hp (i : Tile m) := local_spin_bounds J K w hK hw hn i c
    have low (i : Tile m) : b*(1+t i*X) ≤ 2*spinIAT J K (i,c) := by
      cases he : unfrustrated J i with
      | false => simp [t,he]; linarith [(hp i).1]
      | true =>
        have h := (hp i).2 he
        rw [sub_eq_add_neg,Real.exp_add] at h
        simp only [t,he,if_true,one_mul]
        dsimp only [b,X]
        dsimp only [b] at hb₁
        linarith [(hp i).1]
    have h := sum_le_sum (s := univ) fun i _ => low i
    simp only [← mul_sum,sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,
      mul_one,ht] at h
    change M*_ ≤ _
    dsimp [M,b,X] at h ⊢
    linarith only [h]
  · intro c
    have hf (i : Tile m) : scale w K (unfrustrated J i) ≤ 4096*Real.exp (16*w)*(1+t i*X) := by
      unfold scale
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      cases he : unfrustrated J i <;> simp [t,he,X]
    have h := sum_le_sum (s := univ) fun i _ => hf i
    simp only [← mul_sum,sum_add_distrib,← sum_mul,sum_const,card_univ,nsmul_eq_mul,
      mul_one,ht] at h
    have z := sum_IAT_by_corner J K w hK hw hn hr c
    have hz := z.trans (mul_le_mul_of_nonneg_left h (by positivity))
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hz
    change _ ≤ M*_
    dsimp only [M,X] at hz h0 ⊢
    linarith only [hz,h0]

theorem all_spin_IAT_upper (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w)
    (hr : 4*Real.tanh (2*w)<1) (i : Tile m) (c : Corner) :
    spinIAT J K (i,c) ≤ (8192*(spread w)^2*Real.exp (16*w))*Real.exp (4*K) := by
  obtain ⟨A,hA,row,_,h⟩ := spatial_IAT J K w hK hw hn hr c
  let B := 4096*Real.exp (16*w)*Real.exp (4*K)
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hd (j) : Real.sqrt (scale w K (unfrustrated J j)) ≤ Real.sqrt B := by
    apply Real.sqrt_le_sqrt
    unfold scale B
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr; split <;> linarith
  have hs : (∑ j,A i j*Real.sqrt (scale w K (unfrustrated J j))) ≤ spread w*Real.sqrt B := by
    calc
      _ ≤ ∑ j,A i j*Real.sqrt B := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hd j) (hA i j)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row i) (Real.sqrt_nonneg _)
  have z := (sq_le_sq₀ (sum_nonneg fun j _ => mul_nonneg (hA i j) (Real.sqrt_nonneg _))
    (mul_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hr.le)) (Real.sqrt_nonneg _))).2 hs
  rw [mul_pow,Real.sq_sqrt hb] at z
  change _ ≤ (spread w)^2*B at z
  dsimp only [B] at z
  linarith only [z,h i]

end PlaquetteGap.Ising
