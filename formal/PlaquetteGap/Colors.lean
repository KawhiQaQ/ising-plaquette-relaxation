import PlaquetteGap.Continuous
import PlaquetteGap.Autocorrelation
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
def colorKey (b : Bool) : SpinState m → SpinState m := mask (fun i => decide (color i=b))
def shade (c : Corner) := xor c.1 c.2

theorem color_complementary (b : Bool) :
    complementary (colorKey (!b) : SpinState m → _) (colorKey b) := by
  intro x y
  refine ⟨fun i c => if color (i,c)=b then x i c else y i c,?_,?_⟩ <;>
    (funext i c; cases h : color (i,c) <;> cases b <;> simp [colorKey,mask,h])

theorem keeps_spin (p : SpinState m → ℝ) (hp : ∀ x,0<p x) (i : Tile m) (c : Corner) :
    refreshMap p (colorKey (!(shade c))) (observable i c)=observable i c := by
  have h (s : SpinState m) : observable i c (colorKey (!(shade c)) s)=observable i c s := by
    simp [observable,colorKey,mask,color,shade]
  funext x
  have he := refresh_constant_on p hp (colorKey (!(shade c))) (observable i c) x
  change refresh p (colorKey (!(shade c))) (observable i c) x=observable i c x
  simpa only [h] using he

theorem key_absorb (i : Site m) :
    colorKey (color i) ∘ siteKey i = colorKey (color i) := by
  funext x t d
  by_cases h : (t,d)=i
  · have he : color (t,d)=color i := congrArg color h
    simp [colorKey,siteKey,mask,he]
  · simp [colorKey,siteKey,mask,h]

theorem site_cost_color (p : SpinState m → ℝ) (hp : ∀ x,0<p x) (k : SpinState m → ℝ)
    (b : Bool) (hk : refreshMap p (colorKey (!b)) k=k) (i : Site m) :
    energy p (siteKey i) k ≤ energy p (colorKey b) k := by
  by_cases h : color i=b
  · subst b
    apply energy_refinement p k hp (siteKey i) (colorKey (color i)) (colorKey (color i))
    exact fun x => congrFun (key_absorb i) x
  · have he : color i=(!b) := by cases b <;> cases h' : color i <;> simp_all
    have same (x : SpinState m) : k (siteKey i x)=k x := by
      have h' := congrFun (key_absorb i) x
      change colorKey (color i) (siteKey i x)=colorKey (color i) x at h'
      rw [he] at h'
      have hx := congrArg (meanAt p k (colorKey (!b))) h'
      change refreshMap p (colorKey (!b)) k (siteKey i x)=refreshMap p (colorKey (!b)) k x at hx
      simpa [hk] using hx
    have hk' (x) := refresh_constant_on p hp (siteKey i) k x
    simp_rw [same] at hk'
    have hz := (energy_zero_iff p k hp (siteKey i)).2 (funext fun x => (hk' x).symm)
    rw [hz]; exact energy_nonneg p k (fun x => (hp x).le) _

theorem color_energy_le_one (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    energy (gibbs J K) (colorKey (shade c)) (observable i c) ≤ 1 := by
  rw [← spin_unit J K i c]
  apply (energy_le_trial _ _ (gibbs_pos J K) _ (fun _ => 0)).trans_eq
  apply sum_congr rfl; intro x _; dsimp; ring

theorem even_color_energy (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (c : Corner) (hev : unfrustrated J i=true) :
    energy (gibbs J K) (colorKey (shade c)) (observable i c) ≤ 64*Real.exp (16*w-4*K) := by
  apply (energy_le_trial (gibbs J K) (observable i c) (gibbs_pos J K) (colorKey (shade c))
    (adjacentPrediction J i c)).trans
  have he : color (i,Square.opposite c) ≠ shade c := by
    rcases c with ⟨a,b⟩; cases a <;> cases b <;> simp [color,shade,Square.opposite]
  simpa [residualCost,adjacentPrediction,observable,colorKey,mask,he] using prediction_cost J K w hK hw hn i c hev

theorem actual_iat_resolvent (J : Couplings m) (K : ℝ) (i : Tile m) (c : Corner) :
    let p := gibbs J K
    let h := observable i c
    ∃ u : SpinState m → ℝ, refreshMap p (colorKey (!(shade c))) u=u ∧
      pair p h u=energy p (colorKey (shade c)) u ∧
      spinIAT J K (i,c)=2*energy p (colorKey (shade c)) u-1 ∧
      1 ≤ energy p (colorKey (shade c)) u*energy p (colorKey (shade c)) h ∧
      Summable (fun n : ℕ => pair p h ((sweep J K)^[n] h)) := by
  have h := spin_resolvent (gibbs J K) (gibbs_pos J K) (gibbs_sum J K)
    (colorKey (!(shade c))) (colorKey (shade c)) (color_complementary (shade c))
    (observable i c) (spin_expectation J K i c) (keeps_spin _ (gibbs_pos J K) i c)
    (spin_unit J K i c) (shade c)
  have orderEq : (if shade c then
        (refreshMap (gibbs J K) (colorKey (!(shade c))) ∘ refreshMap (gibbs J K) (colorKey (shade c)))
      else (refreshMap (gibbs J K) (colorKey (shade c)) ∘ refreshMap (gibbs J K) (colorKey (!(shade c))))) =
      sweep J K := by cases hh : shade c <;> rfl
  dsimp only at h ⊢
  rw [orderEq] at h
  exact h
end PlaquetteGap.Ising
