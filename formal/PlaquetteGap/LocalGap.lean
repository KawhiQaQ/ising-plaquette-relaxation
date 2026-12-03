import PlaquetteGap.Square
import PlaquetteGap.Coordinate

noncomputable section
open Finset Function
namespace PlaquetteGap.Ising.Square
def pattern {m} (J : Couplings m) (i : Tile m) :=
  compose (J.horizontal i false) (J.horizontal i true) (J.vertical i false) (J.vertical i true)
theorem spin_signed (b : Bool) : (signed b : ℝ) = spin b := by cases b <;> norm_num [signed,spin]

theorem score_model {m} (J : Couplings m) (i : Tile m) (s : Word) :
    (score (pattern J i) s : ℝ) = localInteraction J i (view s) := by
  simp only [score,pattern,view_compose,Bool.false_eq_true,if_false,if_true,
    Int.cast_add,Int.cast_mul,spin_signed,localInteraction,Fintype.sum_bool]
  ring

theorem parity_model {m} (J : Couplings m) (i : Tile m) : even (pattern J i) = unfrustrated J i := by
  unfold even unfrustrated pattern
  simp only [view_compose,Bool.false_eq_true,if_false,if_true]
  congr 1
  apply propext
  rw [← Int.cast_inj (α := ℝ)]
  simp [spin_signed]

theorem edge_payment {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (p f : Ω → ℝ) (hp : ∀ v, 0 < p v) (key : Ω → κ) (x y s : Ω) (hkey : key x=key y)
    (B : ℝ) (hB : 0 ≤ B) (hx : p s ≤ B*p x) (hy : p s ≤ B*p y) :
    p s*(f x-f y)^2 ≤ 4*B*energy p key f := by
  have hcoord (v : Ω) : p v * (f v-refresh p key f v)^2 ≤ energy p key f :=
    single_le_sum (fun v _ => mul_nonneg (hp v).le (sq_nonneg _)) (mem_univ v)
  have hm : refresh p key f x = refresh p key f y := congrArg (meanAt p f key) hkey
  have h₁ := mul_le_mul_of_nonneg_left (hcoord x) hB
  have h₂ := mul_le_mul_of_nonneg_left (hcoord y) hB
  have h₃ := mul_le_mul_of_nonneg_right hx (sq_nonneg (f x-refresh p key f x))
  have h₄ := mul_le_mul_of_nonneg_right hy (sq_nonneg (f y-refresh p key f y))
  rw [← hm] at h₂ h₄
  have hh : (f x-f y)^2 ≤ 2*(f x-refresh p key f x)^2+2*(f y-refresh p key f x)^2 :=
    by nlinarith only [sq_nonneg (f x+f y-2*refresh p key f x)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (hp s).le,h₁,h₂,h₃,h₄]

def localKey (c : Corner) : (Corner → Bool) → (Corner → Bool) := outside false c

theorem path_variance {m} (J : Couplings m) (i : Tile m) (K : ℝ) (hK : 0 ≤ K)
    (f : (Corner → Bool) → ℝ) :
    energy (boltzmann (fun v => K*localInteraction J i v)) (fun _ => ()) f ≤
      1024 * Real.exp (K*(barrier (pattern J i) : ℝ)) *
       ∑ c : Corner, energy (boltzmann (fun v => K*localInteraction J i v)) (localKey c) f := by
  let j := pattern J i
  let A := fun v => K*localInteraction J i v
  let p := boltzmann A
  let B := Real.exp (K*(barrier j : ℝ))
  let E := ∑ c : Corner, energy p (localKey c) f
  have hB : 0 ≤ B := (Real.exp_pos _).le
  have hb : (0:ℤ) ≤ barrier j := by unfold barrier; split <;> decide
  have hs (s a : Word) (h : score j s ≤ score j a+barrier j) : p (view s) ≤ B * p (view a) := by
    have hs' : (score j s : ℝ) ≤ (score j a : ℝ)+(barrier j : ℝ) := by exact_mod_cast h
    change Real.exp (A (view s)) /partition A ≤ Real.exp (K*(barrier j : ℝ)) *
      (Real.exp (A (view a))/partition A)
    rw [← mul_div_assoc,← Real.exp_add]
    apply div_le_div_of_nonneg_right _ (partition_pos _).le
    apply Real.exp_le_exp.mpr
    dsimp [A]
    rw [← score_model J i s,← score_model J i a]
    change K*(score j s : ℝ) ≤ K*(barrier j : ℝ)+K*(score j a : ℝ)
    linarith only [mul_le_mul_of_nonneg_left hs' hK]
  have he (s a b : Word) (hab : edge a b) (ha : score j s ≤ score j a+barrier j)
      (hb' : score j s ≤ score j b+barrier j) : p (view s)*(f (view a)-f (view b))^2 ≤ 4*B*E := by
    obtain ⟨c,hc⟩ := hab
    have hkey : localKey c (view a) = localKey c (view b) := by
      funext d
      by_cases h : d=c <;> simp [localKey,outside,update_apply,h,hc]
    have hE : energy p (localKey c) f ≤ E := single_le_sum
      (fun k _ => energy_nonneg p f (fun x => (boltzmann_pos A x).le) (localKey k)) (mem_univ c)
    exact (edge_payment p f (boltzmann_pos A) (localKey c) _ _ _ hkey B hB
      (hs s a ha) (hs s b hb')).trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hpoint (s : Word) : p (view s)*(f (view s)-f (view (root j)))^2 ≤ 64*B*E := by
    obtain ⟨a,b,c,hp⟩ := path_exists j s
    have h₀ := he s s a hp.e₀ (by omega) hp.h1
    have h₁ := he s a b hp.e₁ hp.h1 hp.h2
    have h₂ := he s b c hp.e₂ hp.h2 hp.h3
    have h₃ := he s c (root j) hp.e₃ hp.h3 hp.h4
    let d₀ := f (view s)-f (view a)
    let d₁ := f (view a)-f (view b)
    let d₂ := f (view b)-f (view c)
    let d₃ := f (view c)-f (view (root j))
    have hcs : (d₀+d₁+d₂+d₃)^2 ≤ 4*(d₀^2+d₁^2+d₂^2+d₃^2) := by
      nlinarith only [sq_nonneg (d₀-d₁),sq_nonneg (d₀-d₂),sq_nonneg (d₀-d₃),
        sq_nonneg (d₁-d₂),sq_nonneg (d₁-d₃),sq_nonneg (d₂-d₃)]
    have hid : d₀+d₁+d₂+d₃ = f (view s)-f (view (root j)) := by dsimp [d₀,d₁,d₂,d₃]; ring
    rw [hid] at hcs
    have hh := mul_le_mul_of_nonneg_left hcs (boltzmann_pos A (view s)).le
    change p (view s)*_ ≤ _ at hh
    dsimp [d₀,d₁,d₂,d₃] at hh
    nlinarith only [hh,h₀,h₁,h₂,h₃]
  refine (energy_le_trial p f (boltzmann_pos A) (fun _ => ()) (fun _ => f (view (root j)))).trans ?_
  calc
    _ ≤ ∑ _ : Corner → Bool, 64*B*E := by
      apply sum_le_sum
      intro x _
      simpa [view_encode] using hpoint (encode x)
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_pi,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
      change (16:ℝ)*(64*B*E) = 1024*B*E
      ring

theorem local_gap {m} [NeZero m] (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (s : SpinState m) (f : (Corner → Bool) → ℝ) :
    Real.exp (-16*w) * (1024*Real.exp (if unfrustrated J i then 4*K else 0))⁻¹ *
      energy (boltzmann (fun a => potential J K (update s i a))) (fun _ => ()) f ≤
        ∑ c : Corner, energy (boltzmann (fun a => potential J K (update s i a))) (localKey c) f := by
  apply local_poincare J K w hw hn i s localKey _ (by positivity)
  intro f
  have h := path_variance J i K hK f
  have hb : K*(barrier (pattern J i) : ℝ) = if unfrustrated J i then 4*K else 0 := by
    unfold barrier; rw [parity_model]; split <;> norm_num <;> ring
  rw [hb] at h
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [h]
end PlaquetteGap.Ising.Square
