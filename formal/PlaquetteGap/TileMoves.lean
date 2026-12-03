import PlaquetteGap.Targeted
import PlaquetteGap.Bonds
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

abbrev TileMove (m : ℕ) := Tile m × Option Corner
def moveKey (v : TileMove m) : SpinState m → SpinState m :=
  match v.2 with
  | none => outside (fun _ => false) v.1
  | some c => siteKey (v.1,c)

private def Choice : Option Corner → Type
  | none => Face
  | some _ => Bool
private instance (k : Option Corner) : Fintype (Choice k) := by cases k <;> dsimp [Choice] <;> infer_instance
private instance (k : Option Corner) : Nonempty (Choice k) := by cases k <;> dsimp [Choice] <;> infer_instance
private def fill : (k : Option Corner) → Face → Choice k → Face
  | none, _, b => b
  | some c, old, b => update old c b
private def draw (x : SpinState m) (v : TileMove m) (a : Choice v.2) :=
  update x v.1 (fill v.2 (x v.1) a)
private def law (J : Couplings m) (K : ℝ) (x : SpinState m) (v : TileMove m) :=
  boltzmann (fun a => potential J K (draw x v a))

private theorem move_apply (J : Couplings m) (K : ℝ) (v : TileMove m) (f : SpinState m → ℝ) (x : SpinState m) :
    refreshMap (gibbs J K) (moveKey v) f x = ∑ a, law J K x v a * f (draw x v a) := by
  obtain ⟨i,_|c⟩ := v
  · change refresh (gibbs J K) (outside (fun _ => false) i) f x =
        ∑ a : Face,boltzmann (fun a => potential J K (update x i a)) a * f (update x i a)
    rw [refresh_outside]
    unfold blockMean
    exact sum_congr rfl fun a _ => congrArg (fun t => t*f (update x i a)) (coordProb_exp (potential J K) i x a)
  · change refreshMap (gibbs J K) (siteKey (i,c)) f x =
        ∑ a : Bool,boltzmann (fun a => potential J K (write x (i,c) a)) a * f (write x (i,c) a)
    rw [site_apply]; apply sum_congr rfl; intro a _
    congr 1
    let V := potential J K
    simp only [siteProb,gibbs,← sum_div,div_div_div_cancel_right₀ (partition_pos V).ne']
    apply div_div_div_cancel_right₀
    exact (partition_pos V).ne'

private theorem law_far (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (x : SpinState m) (u v : TileMove m) (hne : u.1 ≠ v.1) (far : multiplicity u.1 v.1=0)
    (e : Choice v.2) : law J K (draw x v e) u = law J K x u := by
  let V := potential J K
  let b := Classical.arbitrary (Choice u.2)
  let δ := V (draw (draw x v e) u b) - V (draw x u b)
  have ident : (fun a => V (draw (draw x v e) u a)) = fun a => V (draw x u a) + δ := by
    funext a
    have h := potential_mixed J K w hw hn x u.1 v.1 hne
      (fill u.2 (x u.1) a) (fill u.2 (x u.1) b) (fill v.2 (x v.1) e)
    rw [far,Nat.cast_zero,mul_zero,abs_nonpos_iff] at h
    dsimp [δ,draw]
    simp only [update_of_ne hne]
    change V _ - V _ - (V _ - V _) = 0 at h
    linarith only [h]
  unfold law
  change boltzmann (fun a => V (draw (draw x v e) u a)) = _
  rw [ident,boltzmann_add_const]

private theorem draw_comm (x : SpinState m) (u v : TileMove m) (a : Choice u.2) (b : Choice v.2)
    (hne : u.1 ≠ v.1) : draw (draw x u a) v b = draw (draw x v b) u a := by
  simp only [draw,update_of_ne hne,update_of_ne hne.symm]
  exact update_comm hne ..

def moveOverlap (u v : TileMove m) : ℝ :=
  (if u.1=v.1 then 1 else 0) + (multiplicity u.1 v.1 : ℝ)
theorem move_overlap_nonneg (u v : TileMove m) : 0 ≤ moveOverlap u v := by
  unfold moveOverlap; split <;> positivity
theorem move_commute (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (u v : TileMove m) (far : moveOverlap u v < 1) (f : SpinState m → ℝ) :
    refreshMap (gibbs J K) (moveKey u) (refreshMap (gibbs J K) (moveKey v) f) =
    refreshMap (gibbs J K) (moveKey v) (refreshMap (gibbs J K) (moveKey u) f) := by
  have hne : u.1 ≠ v.1 := by
    intro he; simp only [moveOverlap,he,ite_true] at far; linarith [Nat.cast_nonneg (α := ℝ) (multiplicity v.1 v.1)]
  have h : multiplicity u.1 v.1 = 0 := by
    simp only [moveOverlap,if_neg hne,zero_add] at far
    exact Nat.lt_one_iff.mp (by exact_mod_cast far)
  have h' := (multiplicity_symm v.1 u.1).trans h
  funext x
  simp only [move_apply,law_far J K w hw hn x u v hne h,law_far J K w hw hn x v u hne.symm h',mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [draw_comm _ u v _ _ hne]; ring

theorem move_overlap_row (u : TileMove m) : (∑ v,moveOverlap u v) = 25 := by
  rw [Fintype.sum_prod_type (fun v : TileMove m => moveOverlap u v)]
  have card : Fintype.card (Option Corner) = 5 := by decide
  simp only [moveOverlap,sum_const,card_univ,card,nsmul_eq_mul, Nat.cast_ofNat,← mul_sum,sum_add_distrib,
    sum_ite_eq,mem_univ,ite_true,multiplicity_row]
  norm_num

theorem move_overlap_col (v : TileMove m) : (∑ u,moveOverlap u v) = 25 := by
  have symm (u : TileMove m) : moveOverlap u v = moveOverlap v u := by
    by_cases h : u.1=v.1
    · simp [moveOverlap,h]
    · simp [moveOverlap,h,Ne.symm h,multiplicity_symm u.1 v.1]
  simpa only [symm] using move_overlap_row v

end PlaquetteGap.Ising
