import PlaquetteGap.Disintegration

open Finset Function
namespace PlaquetteGap.Ising.Square

def opposite (c : Corner) : Corner := (c.1,!c.2)
def satisfied (j s : Word) (c : Corner) :=
  decide (signed (view j (false,c.1))*signed (view s (opposite c)) = signed (view s c))

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem defect_cost : ∀ j s : Word, ∀ c : Corner, even j = true → satisfied j s c = false →
    score j s + 4 ≤ score j (root j) := by decide

end PlaquetteGap.Ising.Square
noncomputable section
namespace PlaquetteGap.Ising
open Square
variable {m : ℕ} [NeZero m]

def adjacentPrediction (J : Couplings m) (i : Tile m) (c : Corner) (s : SpinState m) :=
  spin (J.horizontal i c.1)*observable i (opposite c) s

theorem adj_diff (J : Couplings m) (i : Tile m) (c : Corner) (s : Word) :
    (spin (view s c)-spin (J.horizontal i c.1)*spin (view s (opposite c)))^2 =
      if satisfied (pattern J i) s c then 0 else 4 := by
  have h (a b v : Bool) : (spin v-spin a*spin b)^2 =
      if decide (signed a*signed b=signed v) then 0 else 4 := by
    cases a <;> cases b <;> cases v <;> norm_num [spin,signed]
  rw [h]
  have he : view (pattern J i) (false,c.1) = J.horizontal i c.1 := by
    rw [pattern,view_compose]; cases c.1 <;> rfl
  simp only [satisfied,he]

theorem score_penalty (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K) (hw : WeakBound J w)
    (i : Tile m) (x : SpinState m) (hn : 0 ≤ w) (c : Corner)
    (hev : unfrustrated J i=true) (s : Word) (bad : satisfied (pattern J i) s c = false) :
    coordProb (gibbs J K) i x (view s) ≤ Real.exp (16*w-4*K) := by
  let j := pattern J i
  let r := view (root j)
  let A := fun a => K*localInteraction J i a + incidentEnergy J i (update x i a)
  have hsc := defect_cost j s c ((parity_model J i).trans hev) bad
  have hh : (score j s : ℝ)+4 ≤ (score j (root j) : ℝ) := by exact_mod_cast hsc
  have he : A (view s) ≤ (16*w-4*K)+A r := by
    have h₁ := (abs_le.mp (incident_abs J w hw hn i (update x i (view s)))).2
    have h₂ := (abs_le.mp (incident_abs J w hw hn i (update x i r))).1
    dsimp only [A,r]
    simp only [← score_model]
    change K*(score j s : ℝ)+_ ≤ _ + (K*(score j (root j) : ℝ)+_)
    dsimp only [r] at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hh hK]
  have den : Real.exp (A r) ≤ partition A :=
    single_le_sum (fun a _ => (Real.exp_pos (A a)).le) (mem_univ r)
  change coordProb (boltzmann (potential J K)) i x (view s) ≤ _
  rw [coordProb_exp,local_law]
  change Real.exp (A (view s))/partition A ≤ _
  apply (div_le_iff₀ (partition_pos A)).2
  calc _ ≤ Real.exp ((16*w-4*K)+A r) := Real.exp_le_exp.mpr he
       _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left den (Real.exp_pos _).le

theorem prediction_cost (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (c : Corner) (hev : unfrustrated J i=true) :
    (∑ x,gibbs J K x*(observable i c x-adjacentPrediction J i c x)^2) ≤
      64*Real.exp (16*w-4*K) := by
  let p := gibbs J K
  let G := fun x => (observable i c x-adjacentPrediction J i c x)^2
  let B := Real.exp (16*w-4*K)
  have hb (x : SpinState m) (s : Word) : coordProb p i x (view s)*G (update x i (view s)) ≤ 4*B := by
    dsimp only [G,observable,adjacentPrediction]
    simp only [update_self,adj_diff]
    cases h : satisfied (pattern J i) s c with
    | true => simp [B,Real.exp_pos]; positivity
    | false =>
      simp only [Bool.false_eq_true,if_false]
      have hq := score_penalty J K w hK hw i x hn c hev s h
      change _ ≤ 4*Real.exp _
      linarith only [hq]
  have hx (x : SpinState m) : blockMean p G i x ≤ 64*B := by
    unfold blockMean
    calc
      _ ≤ ∑ _ : Face, 4*B := sum_le_sum fun a _ => by simpa only [view_encode] using hb x (encode a)
      _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul]; change (16:ℝ)*(4*B)=_; ring
  change (∑ x,p x*G x) ≤ 64*B
  rw [← integrate_block p G (gibbs_pos J K) i]
  calc
    _ ≤ ∑ x,p x*(64*B) := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx x) (gibbs_pos J K x).le
    _ = _ := by rw [← sum_mul,gibbs_sum,one_mul]

end PlaquetteGap.Ising
