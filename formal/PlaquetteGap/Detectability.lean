import PlaquetteGap.ColorLayer
noncomputable section
open Finset Function
open scoped InnerProductSpace
namespace PlaquetteGap
variable {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
def weightedNorm (p : Ω → ℝ) (hp : ∀ x,0<p x) (f : Ω → ℝ) := ‖sqrtWeight p hp f‖
theorem weighted_square (p f : Ω → ℝ) (hp : ∀ x,0<p x) :
    (weightedNorm p hp f)^2 = pair p f f := by
  rw [← pair_weight p hp,real_inner_self_eq_norm_sq]; rfl
theorem refresh_contraction (p f : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    weightedNorm p hp (refreshMap p key f) ≤ weightedNorm p hp f ∧
    weightedNorm p hp (f-refreshMap p key f) ≤ weightedNorm p hp f := by
  have z := projection_loss p f hp key
  rw [energy_pair,← weighted_square p _ hp,← weighted_square p _ hp,← weighted_square p _ hp] at z
  constructor <;> unfold weightedNorm at * <;> nlinarith only [z,norm_nonneg (sqrtWeight p hp f),
    norm_nonneg (sqrtWeight p hp (refreshMap p key f)),norm_nonneg (sqrtWeight p hp (f-refreshMap p key f)),
    sq_nonneg ‖sqrtWeight p hp (refreshMap p key f)‖,sq_nonneg ‖sqrtWeight p hp (f-refreshMap p key f)‖]

theorem norm_change (p f g : Ω → ℝ) (hp : ∀ x,0<p x) (key : Ω → κ) :
    weightedNorm p hp (g-refreshMap p key g) ≤
      weightedNorm p hp (f-refreshMap p key f) + weightedNorm p hp (f-g) := by
  let R := refreshMap p key
  have eqn : g-R g=(f-R f)-((f-g)-R (f-g)) := by rw [map_sub]; abel
  change weightedNorm p hp (g-R g) ≤ _
  rw [eqn]
  have h : weightedNorm p hp ((f-R f)-((f-g)-R (f-g))) ≤
      weightedNorm p hp (f-R f)+weightedNorm p hp ((f-g)-R (f-g)) := by
    unfold weightedNorm; rw [map_sub]; exact norm_sub_le ..
  exact h.trans (add_le_add le_rfl (refresh_contraction p (f-g) hp key).2)
end PlaquetteGap

namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

set_option maxHeartbeats 1500000 in
theorem layer_losses (J : Couplings m) (K : ℝ) (b : Bool) (v : SpinState m → ℝ)
    (s : Finset (Site m)) (hs : ∀ i ∈ s,color i=b) :
    let p := gibbs J K
    let R := fun i => refreshMap p (siteKey i)
    let B := refreshMap p (colorKey b)
    let N := weightedNorm p (gibbs_pos J K)
    ∃ z : SpinState m → ℝ, ∃ a : Site m → ℝ,
      (∀ i,0 ≤ a i) ∧ (∀ i,i ∉ s → a i=0) ∧
      (∀ i∈s,R i z=z) ∧ B z=B v ∧
      N z ^2 + (∑ j,(a j)^2)=N v ^2 ∧
      ∀ i,R i v=v → N (z-R i z) ≤ ∑ j ∈ neighborhood i,a j := by
  let p := gibbs J K
  let R := fun i => refreshMap p (siteKey i)
  let B := refreshMap p (colorKey b)
  let N := weightedNorm p (gibbs_pos J K)
  dsimp only
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨v,fun _ => 0,by simp,by simp,by simp,rfl,by simp,?_⟩
    intro i hi
    rw [hi,sub_self]; simp [weightedNorm]
  | @insert j t hnot ih =>
    obtain ⟨z,a,ha,ha₀,hfix,hB,hloss,hres⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    let L := N (z-R j z)
    let a' := fun i => a i + if i=j then L else 0
    have hj := hs j (mem_insert_self ..)
    have pos : 0 ≤ L := norm_nonneg _
    have ja : a j=0 := ha₀ j hnot
    refine ⟨R j z,a',fun i => add_nonneg (ha i) (by split <;> positivity),?_,?_,?_,?_,?_⟩
    · intro i hi
      have ht : i ∉ t := fun h => hi (mem_insert_of_mem h)
      have hj' : i≠j := fun h => hi (h ▸ mem_insert_self ..)
      simp [a',ha₀ i ht,hj']
    · intro i hi
      obtain hEq|hi := mem_insert.mp hi
      · subst i; exact projection_idem p z (gibbs_pos J K) (siteKey j)
      · have hne : i≠j := fun h => hnot (h ▸ hi)
        have hc : color i=b := hs i (mem_insert_of_mem hi)
        have no : j ∉ neighborhood i := fun h => different_color_of_neighbor i j h (hc.trans hj.symm)
        have hh := site_maps_commute J K i j hne no z
        change R i (R j z)=R j (R i z) at hh
        change R i (R j z)=R j z
        exact hh.trans (congrArg (R j) (hfix i hi))
    · have hh := color_absorbs_site p z (gibbs_pos J K) j
      rw [hj] at hh
      exact hh.trans hB
    · have e := projection_loss p z (gibbs_pos J K) (siteKey j)
      rw [energy_pair] at e
      have eqn (i : Site m) : (a' i)^2=(a i)^2+(if i=j then L^2 else 0) := by
        by_cases h : i=j <;> simp [a',h,ja]
      simp_rw [eqn,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
      rw [← weighted_square p _ (gibbs_pos J K),← weighted_square p _ (gibbs_pos J K),
        ← weighted_square p _ (gibbs_pos J K)] at e
      change N z^2=L^2+N (R j z)^2 at e
      change N z^2+_=N v^2 at hloss
      change N (R j z)^2+_=N v^2
      linarith only [e,hloss]
    · intro i hi
      have iz := hres i hi
      have right : (∑ k ∈ neighborhood i,a' k)=(∑ k ∈ neighborhood i,a k)+(if j ∈ neighborhood i then L else 0) := by
        simp [a',sum_add_distrib]
      rw [right]
      by_cases hn : j ∈ neighborhood i
      · rw [if_pos hn]
        exact (norm_change p z (R j z) (gibbs_pos J K) (siteKey i)).trans (add_le_add iz le_rfl)
      · rw [if_neg hn,add_zero]
        by_cases eq : i=j
        · subst i
          have h := projection_idem p z (gibbs_pos J K) (siteKey j)
          change R j (R j z)=R j z at h
          change N (R j z-R j (R j z)) ≤ _
          rw [h,sub_self]
          exact (show N 0=0 by simp [N,weightedNorm]).le.trans (sum_nonneg fun k _ => ha k)
        · have h := site_maps_commute J K i j eq hn z
          change R i (R j z)=R j (R i z) at h
          change N (R j z-R i (R j z)) ≤ _
          rw [h,← map_sub]
          exact (refresh_contraction p (z-R i z) (gibbs_pos J K) (siteKey j)).1.trans iz

end PlaquetteGap.Ising
