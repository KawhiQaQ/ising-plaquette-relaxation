import PlaquetteGap.Detectability
import PlaquetteGap.Density
noncomputable section
open Finset
namespace PlaquetteGap
variable {Ω I κ : Type*} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- Product of actual conditional expectations; the head acts last on observables. -/
def orderedScan (p : Ω → ℝ) (key : I → Ω → κ) : List I → (Ω → ℝ) → (Ω → ℝ)
  | [], f => f
  | j::l, f => refreshMap p (key j) (orderedScan p key l f)

theorem ordered_append (p : Ω → ℝ) (key : I → Ω → κ) (a b : List I) (f : Ω → ℝ) :
    orderedScan p key (a++b) f = orderedScan p key a (orderedScan p key b f) := by
  induction a with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,orderedScan,ih]

theorem ordered_adjoint (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ)
    (l : List I) (f g : Ω → ℝ) :
    pair p (orderedScan p key l f) g = pair p f (orderedScan p key l.reverse g) := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih =>
    simp only [orderedScan,List.reverse_cons,ordered_append,projection_symm p _ _ hp,ih]

theorem forward_reverse_rayleigh (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ)
    (l : List I) (f : Ω → ℝ) :
    pair p f (orderedScan p key l.reverse (orderedScan p key l f)) =
      pair p (orderedScan p key l f) (orderedScan p key l f) :=
  (ordered_adjoint p hp key l f (orderedScan p key l f)).symm

theorem ordered_mean (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ) (l : List I) (f : Ω → ℝ) :
    meanP p (orderedScan p key l f) = meanP p f := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (mean_refresh p _ hp (key j)).trans ih

theorem ordered_losses (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ) (C : I → I → ℝ)
    (hc : ∀ i j, 0 ≤ C i j) (comm : ∀ i j, C i j < 1 → ∀ f,
      refreshMap p (key i) (refreshMap p (key j) f) = refreshMap p (key j) (refreshMap p (key i) f))
    (l : List I) (unique : l.Nodup) (f : Ω → ℝ) :
    let N := weightedNorm p hp
    let y := orderedScan p key l f
    ∃ a : I → ℝ, (∀ i,0 ≤ a i) ∧ (∀ i,i ∉ l → a i=0) ∧
      N y ^ 2 + (∑ j,(a j)^2) = N f ^ 2 ∧
      ∀ i∈l, N (y-refreshMap p (key i) y) ≤ ∑ j,C i j*a j := by
  let N := weightedNorm p hp
  let R := fun i => refreshMap p (key i)
  induction l with
  | nil => exact ⟨fun _ => 0,by simp,by simp,by simp [orderedScan],by simp⟩
  | cons j l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨a,ha,hs,loss,res⟩ := ih rest
    let z := orderedScan p key l f
    let L := N (z-R j z)
    let b := fun i => a i + if i=j then L else 0
    have pos : 0 ≤ L := norm_nonneg _
    have ja : a j=0 := hs j fresh
    have hb (i) : 0 ≤ b i := add_nonneg (ha i) (by split <;> positivity)
    refine ⟨b,hb,?_,?_,?_⟩
    · intro i hi
      have h : i ≠ j ∧ i ∉ l := by simpa only [List.mem_cons,not_or] using hi
      simp [b,hs i h.2,h.1]
    · have e := projection_loss p z hp (key j)
      rw [energy_pair,← weighted_square p _ hp,← weighted_square p _ hp,← weighted_square p _ hp] at e
      have eqn (i : I) : (b i)^2=(a i)^2+(if i=j then L^2 else 0) := by
        by_cases h : i=j <;> simp [b,h,ja]
      simp_rw [eqn,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      change N z^2=L^2+N (R j z)^2 at e
      change N z^2+_=N f^2 at loss
      change N (R j z)^2+_=N f^2
      linarith only [e,loss]
    · intro i hi
      obtain rfl|old := List.mem_cons.mp hi
      · change N (R i z-R i (R i z)) ≤ _
        have idem : R i (R i z)=R i z := projection_idem p z hp (key i)
        rw [idem,sub_self]
        exact (show N 0=0 by simp [N,weightedNorm]).le.trans (sum_nonneg fun k _ => mul_nonneg (hc i k) (hb k))
      · have prev := res i old
        change N (z-R i z) ≤ _ at prev
        change N (R j z-R i (R j z)) ≤ ∑ k,C i k*b k
        have s : (∑ k,C i k*b k)=(∑ k,C i k*a k)+C i j*L := by
          simp [b,mul_add,sum_add_distrib,mul_ite]
        rw [s]
        by_cases h : 1 ≤ C i j
        · have ch := norm_change p z (R j z) hp (key i)
          exact ch.trans (add_le_add prev (le_mul_of_one_le_left pos h))
        · have hh : R i (R j z)=R j (R i z) := comm i j (lt_of_not_ge h) z
          rw [hh,← map_sub]
          exact ((refresh_contraction p (z-R i z) hp (key j)).1.trans prev).trans
            (le_add_of_nonneg_right (mul_nonneg (hc i j) pos))

theorem ordered_detectability (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ) (C : I → I → ℝ)
    (hc : ∀ i j, 0 ≤ C i j) (comm : ∀ i j, C i j < 1 → ∀ f,
      refreshMap p (key i) (refreshMap p (key j) f) = refreshMap p (key j) (refreshMap p (key i) f))
    (D : ℝ) (hD : 0 ≤ D) (row : ∀ i, ∑ j,C i j ≤ D) (col : ∀ j, ∑ i,C i j ≤ D)
    (l : List I) (unique : l.Nodup) (f : Ω → ℝ) :
    let y := orderedScan p key l f
    (∑ i ∈ l.toFinset, energy p (key i) y) ≤ D^2*(pair p f f-pair p y y) := by
  let y := orderedScan p key l f
  obtain ⟨a,ha,_,loss,res⟩ := ordered_losses p hp key C hc comm l unique f
  have bound := sum_le_sum (s := l.toFinset) (f := fun i => energy p (key i) y)
    (g := fun i => (∑ j,C i j * a j)^2) (fun i hi => by
      rw [energy_pair,← weighted_square p _ hp]
      exact (sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun j _ => mul_nonneg (hc i j) (ha j))).2
        (res i (List.mem_toFinset.mp hi)))
  have ext := sum_le_univ_sum_of_nonneg (s := l.toFinset) (fun i => sq_nonneg (∑ j,C i j*a j))
  have sch := spatial_schur C a D hc hD row col
  rw [weighted_square,weighted_square] at loss
  have ident : (∑ j,(a j)^2)=pair p f f-pair p y y := by change pair p y y+_=pair p f f at loss; linarith
  change (∑ i ∈ l.toFinset, energy p (key i) y) ≤ D^2*(pair p f f-pair p y y)
  rw [← ident]
  exact (bound.trans ext).trans sch

theorem ordered_fixed (p : Ω → ℝ) (key : I → Ω → κ) (l : List I) (f : Ω → ℝ)
    (h : ∀ i ∈ l,refreshMap p (key i) f=f) : orderedScan p key l f=f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [orderedScan,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact h i (by simp)

theorem ordered_single_test (p : Ω → ℝ) (hp : ∀ x,0 < p x) (key : I → Ω → κ)
    (l : List I) (unique : l.Nodup) (j : I) (f : Ω → ℝ)
    (h : ∀ i ∈ l, i ≠ j → refreshMap p (key i) f=f) :
    pair p f (orderedScan p key l f) =
      if j ∈ l then pair p f (refreshMap p (key j) f) else pair p f f := by
  induction l with
  | nil => simp [orderedScan]
  | cons i l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    by_cases eq : i=j
    · subst i
      rw [orderedScan,ordered_fixed p key l f (fun i hi => h i (List.mem_cons_of_mem _ hi)
        (fun he => fresh (he ▸ hi)))]
      simp
    · rw [orderedScan,← projection_symm p f _ hp,h i (by simp) eq,
        ih rest (fun k hk => h k (List.mem_cons_of_mem _ hk))]
      simp [Ne.symm eq]
end PlaquetteGap
