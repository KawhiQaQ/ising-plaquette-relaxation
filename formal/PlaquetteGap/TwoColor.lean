import PlaquetteGap.Projection
import PlaquetteGap.Resolvent
noncomputable section
open Finset Function
namespace PlaquetteGap
variable {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def marginalMap (p : Ω → ℝ) (A : Ω → α) (B : Ω → β) :=
  (refreshMap p A).comp ((refreshMap p B).comp (refreshMap p A))
def centeredMarginal (p : Ω → ℝ) (A : Ω → α) (B : Ω → β) := marginalMap p A B - meanMap p
def complementary (A : Ω → α) (B : Ω → β) := ∀ x y, ∃ z,A z=A x ∧ B z=B y

theorem mean_constant (p : Ω → ℝ) (h1 : ∑ x,p x=1) (c : ℝ) : meanP p (fun _ => c) = c := by
  simp [meanP,← sum_mul,h1]
theorem mean_sub (p f g : Ω → ℝ) : meanP p (f-g)=meanP p f-meanP p g := by
  simp [meanP,mul_sub,sum_sub_distrib]
theorem mean_smul (p f : Ω → ℝ) (c : ℝ) : meanP p (c • f)=c*meanP p f := by
  simp [meanP,mul_left_comm _ c,← mul_sum]

theorem mean_centeredMarginal (p : Ω → ℝ) (hp : ∀ x,0<p x) (h1 : ∑ x,p x=1)
    (A : Ω → α) (B : Ω → β) (f : Ω → ℝ) : meanP p (centeredMarginal p A B f)=0 := by
  change meanP p (refreshMap p A (refreshMap p B (refreshMap p A f)) - fun _ => meanP p f)=0
  simp only [mean_sub,mean_refresh p _ hp,mean_constant p h1,sub_self]

theorem marginal_pair (p : Ω → ℝ) (hp : ∀ x,0<p x) (A : Ω → α) (B : Ω → β) (f g : Ω → ℝ) :
    pair p f (centeredMarginal p A B g) =
    pair p (refreshMap p B (refreshMap p A f)) (refreshMap p B (refreshMap p A g)) -
       meanP p f*meanP p g := by
  change pair p f (refreshMap p A (refreshMap p B (refreshMap p A g))-meanMap p g) = _
  rw [pair_sub_r,pair_mean,← projection_symm p f _ hp A]
  rw [projection_symm p _ _ hp B,projection_idem p _ hp B]

theorem marginal_symmetric (p : Ω → ℝ) (hp : ∀ x,0<p x) (A : Ω → α) (B : Ω → β) (f g : Ω → ℝ) :
    pair p (centeredMarginal p A B f) g = pair p f (centeredMarginal p A B g) := by
  rw [pair_comm,marginal_pair p hp,marginal_pair p hp,pair_comm p (refreshMap p B (refreshMap p A g)),mul_comm]

theorem marginal_spectrum (p : Ω → ℝ) (hp : ∀ x,0<p x) (h1 : ∑ x,p x=1)
    (A : Ω → α) (B : Ω → β) (hc : complementary A B) (f : Ω → ℝ) (hf : f ≠ 0)
    (a : ℝ) (ha : centeredMarginal p A B f = a • f) : 0 ≤ a ∧ a<1 := by
  by_cases hzero : a=0
  · subst a; norm_num
  have h0 := mean_centeredMarginal p hp h1 A B f
  rw [ha,mean_smul] at h0
  have hm := (mul_eq_zero.mp h0).resolve_left hzero
  have hh := marginal_pair p hp A B f f
  rw [ha,pair_scale_r,hm,zero_mul,sub_zero] at hh
  have hpos : 0 < pair p f f := lt_of_le_of_ne (pair_nonneg p f hp)
    (Ne.symm fun h => hf ((pair_zero_iff p f hp).mp h))
  let P := refreshMap p A
  let Q := refreshMap p B
  have hP := projection_loss p f hp A
  have hQ := projection_loss p (P f) hp B
  have eP := energy_nonneg p f (fun x => (hp x).le) A
  have eQ := energy_nonneg p (P f) (fun x => (hp x).le) B
  change a*pair p f f=pair p (Q (P f)) (Q (P f)) at hh
  change pair p f f=_+pair p (P f) (P f) at hP
  change pair p (P f) (P f)=_+pair p (Q (P f)) (Q (P f)) at hQ
  constructor
  · exact nonneg_of_mul_nonneg_left (hh.ge.trans' (pair_nonneg p _ hp)) hpos
  · by_contra! h
    have hbig := mul_le_mul_of_nonneg_right h hpos.le
    have hA : f=P f := (energy_zero_iff p f hp A).mp (by linarith)
    have hB' : P f=Q (P f) := (energy_zero_iff p (P f) hp B).mp (by linarith)
    have hB : f=Q f := hA.trans (hB'.trans (congrArg Q hA.symm))
    have eq (x y : Ω) : f x=f y := by
      obtain ⟨z,hx,hy⟩ := hc x y
      have hzA := congrArg (meanAt p f A) hx
      have hzB := congrArg (meanAt p f B) hy
      change P f z=P f x at hzA
      change Q f z=Q f y at hzB
      rw [← hA] at hzA
      rw [← hB] at hzB
      exact hzA.symm.trans hzB
    let x₀ := Classical.arbitrary Ω
    have he : f = fun _ => f x₀ := funext fun x => eq x x₀
    have hmean : meanP p f = f x₀ := (congrArg (meanP p) he).trans (mean_constant p h1 _)
    exact hf (he.trans (by rw [← hmean,hm]; rfl))

theorem projection_mean_const (p : Ω → ℝ) (hp : ∀ x,0<p x) (A : Ω → α) (c : ℝ) :
    refreshMap p A (fun _ => c) = fun _ => c :=
  funext fun x => refresh_constant_on p hp A (fun _ => c) x

/-- The resolvent for one-color observables has the correct stationary series. -/
theorem marginal_resolvent (p : Ω → ℝ) (hp : ∀ x,0<p x) (h1 : ∑ x,p x=1)
    (A : Ω → α) (B : Ω → β) (hc : complementary A B) (h : Ω → ℝ)
    (hM : meanP p h=0) (hA : refreshMap p A h=h) :
    ∃ u : Ω → ℝ, meanP p u=0 ∧ refreshMap p A u=u ∧ u-marginalMap p A B u=h ∧
      HasSum (fun n : ℕ => pair p h ((marginalMap p A B)^[n] h)) (pair p h u) := by
  let T := centeredMarginal p A B
  let R := marginalMap p A B
  obtain ⟨u,hu,hs⟩ := weighted_resolvent p hp T (marginal_symmetric p hp A B)
    (marginal_spectrum p hp h1 A B hc) h
  have hm0 : meanP p u=0 := by
    have e := congrArg (meanP p) hu
    simpa only [mean_sub,mean_centeredMarginal p hp h1 A B,sub_zero,hM,T] using e
  have centered (v : Ω → ℝ) (hc₀ : meanP p v=0) : T v=R v := by
    change R v - (fun _ => meanP p v) = R v
    rw [hc₀]; exact sub_zero _
  rw [centered u hm0] at hu
  have eqA (v : Ω → ℝ) : refreshMap p A (R v)=R v := projection_idem p _ hp A
  have hproj := congrArg (refreshMap p A) hu
  rw [map_sub,eqA,hA] at hproj
  have hmem : refreshMap p A u=u := sub_left_inj.mp (hproj.trans hu.symm)
  have iter (n : ℕ) : T^[n] h=R^[n] h ∧ meanP p (R^[n] h)=0 := by
    induction n with
    | zero => exact ⟨rfl,hM⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' R,ih.1,centered _ ih.2]
      exact ⟨rfl,by rw [← centered _ ih.2]; exact mean_centeredMarginal p hp h1 A B _⟩
  exact ⟨u,hm0,hmem,hu,by simpa only [fun n => (iter n).1] using hs⟩
end PlaquetteGap
