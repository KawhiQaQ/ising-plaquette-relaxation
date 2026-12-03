import PlaquetteGap.ProductLaw
import PlaquetteGap.Oscillation
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] [DecidableEq S] [Nonempty S]
def localAct (M : S → S → ℝ) (g : S → ℝ) (x : S) := ∑ y,M x y*g y
def composeTables (M N : S → S → ℝ) (x y : S) := ∑ k,M x k*N k y

theorem parallel_sum (M : V → S → S → ℝ) (row : ∀ i x, ∑ y,M i x y=1) (x : V → S) :
    (∑ y : V → S,∏ i,M i (x i) (y i))=1 := by
  rw [← Fintype.prod_sum]; simp [row]

theorem parallel_compose (M N : V → S → S → ℝ) (f : (V → S) → ℝ) :
    parallel M (parallel N f)=parallel (fun i => composeTables (M i) (N i)) f := by
  funext x
  dsimp only [parallel,composeTables]
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [← sum_mul,← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem parallel_observable (M : V → S → S → ℝ) (row : ∀ i x,∑ y,M i x y=1) (i : V)
    (g : S → ℝ) : parallel M (fun x => g (x i))=fun x => localAct (M i) g (x i) := by
  funext x
  let K := fun j z => if i=j then M j (x j) z*g z else M j (x j) z
  have hh (y : V → S) : (∏ j,M j (x j) (y j))*g (y i) = ∏ j,K j (y j) := by
    have he (j : V) : K j (y j) = M j (x j) (y j)*(if i=j then g (y j) else 1) := by
      by_cases h : i=j <;> simp [K,h]
    simp only [he,prod_mul_distrib]; simp
  change (∑ y : V → S,(∏ j,M j (x j) (y j))*g (y i))=_
  simp_rw [hh]
  rw [← Fintype.prod_sum]
  have he (j : V) : (∑ y,K j y)=if i=j then localAct (M j) g (x j) else 1 := by
    by_cases h : i=j <;> simp [K,h,localAct,row]
  simp [he]

theorem parallel_coord (M : V → S → S → ℝ) (nn : ∀ i x y,0≤M i x y) (row : ∀ i x,∑ y,M i x y=1)
    (d : V → ℝ) (tv : ∀ i x y (g : S → ℝ), (∀ b,0≤g b ∧ g b≤1) →
      |localAct (M i) g x-localAct (M i) g y| ≤ d i) (f : (V → S) → ℝ) (i : V) :
    osc (parallel M f) i ≤ d i*osc f i := by
  apply osc_le; intro x e
  let G := fun y : V → S => ∏ j ∈ univ.erase i, M j (x j) (y j)
  let other (y : V → S) := fun b => f (update y i b)
  let base := Classical.arbitrary S
  let weight := fun y => if y i=base then G y else 0
  have mass (H : V → S → S → ℝ) (y : V → S) :
      (∏ j,H j (x j) (y j)) = H i (x i) (y i) * ∏ j ∈ univ.erase i,H j (x j) (y j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have repr (v : V → S) (same : ∀ j,j≠i → v j=x j) :
      parallel M f v = ∑ y : V → S,weight y*localAct (M i) (other y) (v i) := by
    let key := outside base i
    unfold parallel
    rw [← sum_fibers key (fun y => (∏ j,M j (v j) (y j))*f y)]
    apply sum_congr rfl; intro y _
    by_cases hy : y i=base
    · have hy' : key y=y := by funext j; by_cases h : j=i <;> simp [key,outside,update_apply,h,hy]
      rw [← hy',sum_outside]; rw [hy']
      simp only [weight,hy,if_true,localAct,mul_sum,other]
      apply sum_congr rfl; intro c _
      have split := (mul_prod_erase univ (fun j => M j (v j) ((update y i c) j)) (mem_univ i)).symm
      rw [split,update_self]
      have eqn : (∏ j ∈ univ.erase i,M j (v j) (update y i c j))=G y := by
        apply prod_congr rfl; intro j hj
        rw [same j (mem_erase.mp hj).1,update_of_ne (mem_erase.mp hj).1]
      rw [eqn]; ring
    · have empty : fiber key y=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have e := congrFun (mem_filter.mp hz).2 i
        exact hy (by simpa [key,outside] using e.symm)
      simp [empty,weight,hy]
  have wnn (y) : 0≤weight y := by
    dsimp only [weight,G]
    split
    · exact prod_nonneg fun j _ => nn _ _ _
    · rfl
  have wsum : ∑ y,weight y=1 := by
    let H := fun j (z b : S) => if j=i then (if b=base then (1:ℝ) else 0) else M j z b
    have rows (j : V) (z : S) : ∑ b,H j z b=1 := by by_cases h : j=i <;> simp [H,h,row]
    have he (y : V → S) : (∏ j,H j (x j) (y j))=weight y := by
      rw [mass]
      have eqn : (∏ j ∈ univ.erase i,H j (x j) (y j))=G y := by
        apply prod_congr rfl; intro j hj; simp [H,(mem_erase.mp hj).1]
      rw [eqn]; by_cases h : y i=base <;> simp [H,weight,h]
    simpa only [he] using parallel_sum H rows x
  have shift (y : V → S) : |localAct (M i) (other y) e-localAct (M i) (other y) (x i)| ≤ d i*osc f i := by
    let a := osc f i
    obtain ⟨z,_,hz⟩ := exists_min_image univ (other y) univ_nonempty
    have bound (b : S) : 0 ≤ other y b-other y z ∧ other y b-other y z ≤ a := by
      refine ⟨sub_nonneg.mpr (hz b (mem_univ _)),?_⟩
      have h := osc_bounds f i (update y i z) b
      rw [update_idem] at h
      exact (le_abs_self _).trans h
    let g := fun b => (other y b-other y z)/a
    have pos := osc_nonneg f i
    have hg (b : S) : 0≤g b ∧ g b≤1 := by
      by_cases h : a=0
      · simp [g,h]
      · exact ⟨div_nonneg (bound b).1 pos,(div_le_one (lt_of_le_of_ne pos (Ne.symm h))).2 (bound b).2⟩
    have id (b) : other y b=a*g b+other y z := by
      by_cases h : a=0
      · have H := bound b; simp [g,h]; linarith
      · dsimp [g]; field_simp; ring
    have ev (b) : localAct (M i) (other y) b=a*localAct (M i) g b+other y z := by
      unfold localAct
      calc _ = ∑ s,(a*(M i b s*g s)+M i b s*other y z) := sum_congr rfl fun s _ => by rw [id s]; ring
           _ = _ := by rw [sum_add_distrib,← mul_sum,← sum_mul,row,one_mul]
    rw [ev,ev,add_sub_add_right_eq_sub,← mul_sub,abs_mul,abs_of_nonneg pos,mul_comm (d i)]
    exact mul_le_mul_of_nonneg_left (tv i e (x i) g hg) pos
  rw [repr (update x i e) (fun j hj => update_of_ne hj ..),repr x (fun _ _ => rfl),update_self,← sum_sub_distrib]
  calc
    _ ≤ ∑ y,weight y*(d i*osc f i) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro y _
      rw [← mul_sub,abs_mul,abs_of_nonneg (wnn y)]
      exact mul_le_mul_of_nonneg_left (shift y) (wnn y)
    _ = _ := by rw [← sum_mul,wsum,one_mul]
end PlaquetteGap.Ising
