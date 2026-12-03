import PlaquetteGap.Interactions
import PlaquetteGap.Oscillation

noncomputable section
open Function Finset
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
private def crossed (t u i j : Tile m) : ℕ :=
  (if t=i ∧ u=j then 1 else 0) + (if t=j ∧ u=i then 1 else 0)
/-- Parallel torus interfaces are counted individually, also for two tiles per axis. -/
def multiplicity (i j : Tile m) : ℕ :=
  ∑ t : Tile m, ∑ d : Bool, crossed t (stepTile d t) i j

theorem multiplicity_symm (i j : Tile m) : multiplicity i j = multiplicity j i := by
  unfold multiplicity crossed
  apply sum_congr rfl; intro t _; apply sum_congr rfl; intro d _; apply add_comm

theorem multiplicity_row (i : Tile m) : ∑ j : Tile m, (multiplicity i j : ℝ) = 4 := by
  classical
  simp only [multiplicity,Nat.cast_sum,crossed,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]
  have h (t : Tile m) (d : Bool) :
      (∑ j : Tile m, ((if t=i ∧ stepTile d t=j then (1:ℝ) else 0) +
        (if t=j ∧ stepTile d t=i then 1 else 0))) =
      (if t=i then 1 else 0) + (if stepTile d t=i then 1 else 0) := by
    rw [sum_add_distrib]
    have hL : (∑ j : Tile m, if t=i ∧ stepTile d t=j then (1:ℝ) else 0) =
        if t=i then 1 else 0 := by
      split_ifs with h <;> simp only [h,true_and,false_and,if_false,sum_ite_eq,mem_univ,
        if_true,sum_const_zero]
    have hR : (∑ j : Tile m, if t=j ∧ stepTile d t=i then (1:ℝ) else 0) =
        if stepTile d t=i then 1 else 0 := by
      by_cases e : stepTile d t=i <;> simp only [e,and_true,and_false,if_false,
        if_true,sum_ite_eq,mem_univ,sum_const_zero]
    rw [hL,hR]
  simp_rw [sum_comm (s := (univ : Finset (Tile m))) (t := (univ : Finset Bool)), h]
  simp_rw [sum_add_distrib]
  simp_rw [sum_incoming]
  norm_num


private def mixed (F : SpinState m → ℝ) (x : SpinState m) (i j : Tile m)
    (a b e : Corner → Bool) :=
  F (update (update x j e) i a) - F (update x i a) -
    (F (update (update x j e) i b) - F (update x i b))

private theorem single_mixed (F : (Corner → Bool) → ℝ) (x : SpinState m) (i j t : Tile m)
    (hne : i ≠ j) (a b e : Corner → Bool) :
    mixed (fun s => F (s t)) x i j a b e = 0 := by
  by_cases h : t=i <;> simp [mixed,update_apply,h]

private theorem edge_mixed (J : Couplings m) (x : SpinState m) (i j t : Tile m) (d : Bool)
    (hne : i ≠ j) (a b e : Corner → Bool) (w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w) :
    |mixed (fun s => interfaceEnergy J d t (s t) (s (stepTile d t))) x i j a b e| ≤
      8*w*(crossed t (stepTile d t) i j : ℝ) := by
  let u := stepTile d t
  let F := interfaceEnergy J d t
  have h (v₁ v₂ v₃ v₄ : SpinState m) :
      |F (v₁ t) (v₁ u) - F (v₂ t) (v₂ u) - (F (v₃ t) (v₃ u) - F (v₄ t) (v₄ u))| ≤ 8*w := by
    have hh (v : SpinState m) := abs_le.mp (interface_abs J w hw d t (v t) (v u))
    apply abs_le.mpr
    constructor <;> dsimp [F] <;> linarith [(hh v₁).1,(hh v₁).2,(hh v₂).1,(hh v₂).2,
      (hh v₃).1,(hh v₃).2,(hh v₄).1,(hh v₄).2]
  change |mixed (fun s => F (s t) (s u)) x i j a b e| ≤ 8*w*(crossed t u i j : ℝ)
  by_cases hti : t=i ∧ u=j
  · have hh := h (update (update x j e) i a) (update x i a) (update (update x j e) i b) (update x i b)
    have hno : ¬(t=j ∧ u=i) := fun H => hne (hti.1.symm.trans H.1)
    simpa only [crossed,if_pos hti,if_neg hno,add_zero,Nat.cast_one,mul_one,mixed] using hh
  by_cases htj : t=j ∧ u=i
  · have hh := h (update (update x j e) i a) (update x i a) (update (update x j e) i b) (update x i b)
    simpa only [crossed,if_neg hti,if_pos htj,zero_add,Nat.cast_one,mul_one,mixed] using hh
  change |mixed (fun s => F (s t) (s u)) x i j a b e| ≤ 8*w*(crossed t u i j : ℝ)
  by_cases h₁ : t=i <;> by_cases h₂ : t=j <;> by_cases h₃ : u=i <;> by_cases h₄ : u=j <;>
    simp_all [mixed,crossed,update_apply]

theorem potential_mixed (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (x : SpinState m) (i j : Tile m) (hne : i ≠ j) (a b e : Corner → Bool) :
    |mixed (potential J K) x i j a b e| ≤ 8*w*(multiplicity i j : ℝ) := by
  let E (t : Tile m) (d : Bool) (s : SpinState m) := interfaceEnergy J d t (s t) (s (stepTile d t))
  have he : mixed (potential J K) x i j a b e = ∑ t, ∑ d, mixed (E t d) x i j a b e := by
    simp only [mixed,potential,externalInteraction,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    have h := single_mixed (fun z => K*localInteraction J t z) x i j t hne a b e
    simp only [mixed] at h
    simp only [E,sum_sub_distrib]
    linarith
  rw [he]
  simp only [multiplicity,Nat.cast_sum,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro t _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun d _ => edge_mixed J x i j t d hne a b e w hw hn

set_option maxHeartbeats 800000 in
private theorem tanh_multiple (w : ℝ) (hw : 0 ≤ w) (n : ℕ) :
    Real.tanh (2*(w*n)) ≤ n*Real.tanh (2*w) := by
  have add_bound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      Real.tanh (2*(a+b)) ≤ Real.tanh (2*a) + Real.tanh (2*b) := by
    simp only [← exp_ratio_constant]
    rw [mul_add,Real.exp_add]
    have ha' := Real.one_le_exp (show 0 ≤ 4*a by positivity)
    have hb' := Real.one_le_exp (show 0 ≤ 4*b by positivity)
    set A := Real.exp (4*a)
    set B := Real.exp (4*b)
    have h₁ : 0 < A+1 := by linarith
    have h₂ : 0 < B+1 := by linarith
    have h₃ : 0 < A*B+1 := by positivity
    field_simp
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'))
      (show 0 ≤ A*B-1 by nlinarith [mul_le_mul_of_nonneg_right ha' (show 0 ≤ B by linarith)])]
  induction n with
  | zero => simp [Real.tanh_zero]
  | succ n ih =>
    have h := add_bound (w*(n:ℝ)) w (mul_nonneg hw (Nat.cast_nonneg n)) hw
    have hh : Real.tanh (2*(w*(n:ℝ)+w)) ≤ (n:ℝ)*Real.tanh (2*w)+Real.tanh (2*w) := by linarith only [h,ih]
    simpa only [Nat.cast_succ,mul_add,mul_one,add_mul,one_mul] using hh


def influenceMatrix (m : ℕ) [NeZero m] (w : ℝ) (i j : Tile m) :=
  (multiplicity i j : ℝ)*Real.tanh (2*w)

theorem gibbs_influence (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w) :
    BlockInfluence (gibbs J K) (influenceMatrix m w) := by
  intro i j hij x e f hf
  change |(∑ s,coordProb (boltzmann (potential J K)) i (update x j e) s*f s) -
    ∑ s,coordProb (boltzmann (potential J K)) i x s*f s| ≤ _
  simp_rw [coordProb_exp]
  let A := fun a => potential J K (update (update x j e) i a)
  let B := fun a => potential J K (update x i a)
  let k := w*(multiplicity i j : ℝ)
  have h (a b : Corner → Bool) : |A a-B a-(A b-B b)| ≤ 8*k := by
    simpa [k,mul_assoc,mixed,A,B] using potential_mixed J K w hw hn x i j hij a b e
  have hk : 0 ≤ k := mul_nonneg hn (Nat.cast_nonneg _)
  apply (abs_le.mpr ⟨?_,?_⟩).trans (tanh_multiple w hn (multiplicity i j))
  · have hh := bounded_tilt_influence B A f k hk (fun a b => by linarith [(abs_le.mp (h a b)).1]) hf
    change _ ≤ (∑ s, boltzmann A s*f s) - ∑ s, boltzmann B s*f s
    linarith
  · exact bounded_tilt_influence A B f k hk (fun a b => (abs_le.mp (h a b)).2) hf

theorem influence_row (w : ℝ) (i : Tile m) :
    ∑ j, influenceMatrix m w i j = 4*Real.tanh (2*w) := by
  simp [influenceMatrix,← sum_mul,multiplicity_row]
theorem influence_col (w : ℝ) (j : Tile m) :
    ∑ i, influenceMatrix m w i j = 4*Real.tanh (2*w) := by
  simp_rw [influenceMatrix,multiplicity_symm _ j]
  rw [← sum_mul,multiplicity_row]

end PlaquetteGap.Ising
