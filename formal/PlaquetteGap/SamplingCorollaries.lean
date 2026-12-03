import PlaquetteGap.Main

noncomputable section
open Finset
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

def negativeCount (J : Couplings m) := ∑ i : Tile m, ∑ c : Bool,
    ((if J.horizontal i c then 0 else 1) + (if J.vertical i c then 0 else 1) : ℕ)

def frustratedArray (right down : Tile m → Bool → ℝ) : Couplings m :=
  ⟨fun _ c => c,fun _ _ => true,right,down⟩
def exchangedArray (right down : Tile m → Bool → ℝ) (a b : Tile m) : Couplings m :=
  ⟨fun i c => if c then decide (i≠b) else decide (i=a),fun _ _ => true,right,down⟩

theorem baseline_parity (right down : Tile m → Bool → ℝ) (i : Tile m) :
    unfrustrated (frustratedArray right down) i = false := by
  norm_num [unfrustrated,frustratedArray,spin]

theorem exchanged_parity (right down : Tile m → Bool → ℝ) (a b i : Tile m) (hne : a≠b) :
    unfrustrated (exchangedArray right down a b) i = decide (i=a ∨ i=b) := by
  by_cases h : i=a <;> by_cases k : i=b <;> simp_all [exchangedArray,unfrustrated,spin] <;> norm_num

theorem histogram_exchange (right down : Tile m → Bool → ℝ) (a b : Tile m) (hne : a≠b) :
    let J := frustratedArray right down
    let J' := exchangedArray right down a b
    negativeCount J=negativeCount J' ∧ J.right=J'.right ∧ J.down=J'.down ∧
    fraction J=0 ∧ fraction J'=2/(Fintype.card (Tile m) : ℝ) ∧
    hasEven J=false ∧ hasEven J'=true := by
  dsimp only
  have ev := exchanged_parity right down a b
  have he : (univ.filter (fun i => unfrustrated (exchangedArray right down a b) i)) = {a,b} := by
    ext i; simp [exchanged_parity _ _ _ _ _ hne]
  refine ⟨?_,rfl,rfl,by simp [fraction,baseline_parity],by simp [fraction,he,hne],
    by simp [hasEven,baseline_parity],?_⟩
  · have per (i : Tile m) : (∑ c : Bool,
        ((if (exchangedArray right down a b).horizontal i c then 0 else 1)+
        (if (exchangedArray right down a b).vertical i c then 0 else 1) : ℕ)) =
        (if i=a then 0 else 1)+(if i=b then 1 else 0) := by
      by_cases h : i=a <;> by_cases k : i=b <;> simp [exchangedArray,h,k,add_comm]
    have div (i : Tile m) : (if i=a then (0:ℕ) else 1)+(if i=a then 1 else 0)=1 := by split <;> simp
    have hd := sum_congr (s₁ := (univ : Finset (Tile m))) rfl (fun i _ => div i)
    simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hd
    unfold negativeCount
    simp_rw [per,sum_add_distrib]
    simpa [frustratedArray] using hd.symm
  · apply decide_eq_true
    exact ⟨a,by simp [exchanged_parity _ _ _ _ _ hne]⟩

/-- Only two internal signs (of equal magnitude) are exchanged. The rate
and mean-sampling-cost claims hold even when the exterior couplers are nonuniform. -/
theorem two_tile_separation (W : ℝ) (hW : 0≤W) (hρ : 4*Real.tanh (2*W)<1) :
  ∃ lo hi : ℝ,0<lo ∧ 0<hi ∧ ∀ (m : ℕ) [NeZero m]
    (right down : Tile m → Bool → ℝ) (a b : Tile m), a≠b →
    (∀ t c,|right t c|≤W ∧ |down t c|≤W) → ∀ K : ℝ,0≤K →
    let J := frustratedArray right down
    let J' := exchangedArray right down a b
    negativeCount J=negativeCount J' ∧ comparable lo hi (checkerboardGap J K)⁻¹ 1 ∧
    comparable lo hi (checkerboardGap J' K)⁻¹ (Real.exp (4*K)) ∧
    comparable lo hi (averageIAT J' K) (1+2/(Fintype.card (Tile m) : ℝ)*Real.exp (4*K)) := by
  obtain ⟨lo,hi,hl,hh,H⟩ := connected_main W hW hρ
  refine ⟨lo,hi,hl,hh,?_⟩
  intro m _ right down a b hab hw K hK
  obtain ⟨cnt,_,_,_,frac,no,yes⟩ := histogram_exchange right down a b hab
  have h := H m (frustratedArray right down) K hK hw
  have h' := H m (exchangedArray right down a b) K hK hw
  exact ⟨cnt,by simpa [activation,no] using h.2.1,
    by simpa [activation,yes] using h'.2.1,by simpa [frac] using h'.2.2.1⟩

/-- The crossover at f exp(4K) = 1, expressed as two uniform finite-volume implications. -/
theorem sampling_crossover (W : ℝ) (hW : 0≤W) (hρ : 4*Real.tanh (2*W)<1) :
  ∃ lo hi : ℝ,0<lo ∧ 0<hi ∧ ∀ (m : ℕ) [NeZero m] (J : Couplings m) (K : ℝ),
    0≤K → WeakBound J W →
    let x := fraction J*Real.exp (4*K)
    (x≤1 → lo ≤ averageIAT J K ∧ averageIAT J K ≤ 2*hi) ∧
    (1≤x → lo*x ≤ averageIAT J K ∧ averageIAT J K ≤ 2*hi*x) := by
  obtain ⟨lo,hi,hl,hh,H⟩ := connected_main W hW hρ
  refine ⟨lo,hi,hl,hh,?_⟩
  intro m _ J K hK hw
  let x := fraction J*Real.exp (4*K)
  have h := (H m J K hK hw).2.2.1
  change lo*(1+x) ≤ averageIAT J K ∧ averageIAT J K ≤ hi*(1+x) at h
  have hz : 0≤x := by dsimp [x,fraction]; positivity
  constructor
  · intro hx
    change x≤1 at hx
    constructor <;> nlinarith only [h.1,h.2,mul_nonneg hl.le hz,mul_le_mul_of_nonneg_left hx hh.le]
  · intro hx
    change 1≤x at hx
    constructor <;> nlinarith only [h.1,h.2,hl,mul_le_mul_of_nonneg_left hx hh.le]
end PlaquetteGap.Ising
