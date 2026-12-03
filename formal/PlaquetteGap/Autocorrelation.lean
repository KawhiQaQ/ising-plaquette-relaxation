import PlaquetteGap.TwoColor
noncomputable section
open Finset Function
namespace PlaquetteGap
variable {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def iat (p h : Ω → ℝ) (sweep : (Ω → ℝ) → (Ω → ℝ)) :=
  1 + 2 * ∑' n : ℕ, pair p h (sweep^[n+1] h)

theorem projected_iterates (p : Ω → ℝ) (hp : ∀ x,0<p x) (A : Ω → α) (B : Ω → β)
    (h : Ω → ℝ) (hA : refreshMap p A h=h) (n : ℕ) :
    let P := refreshMap p A
    let Q := refreshMap p B
    (P ∘ Q)^[n] h=(marginalMap p A B)^[n] h ∧
    P ((Q ∘ P)^[n] h)=(marginalMap p A B)^[n] h ∧
    P ((marginalMap p A B)^[n] h)=(marginalMap p A B)^[n] h := by
  let P := refreshMap p A
  let Q := refreshMap p B
  let R := marginalMap p A B
  change (P ∘ Q)^[n] h=R^[n] h ∧ P ((Q ∘ P)^[n] h)=R^[n] h ∧ P (R^[n] h)=R^[n] h
  induction n with
  | zero => exact ⟨rfl,hA,hA⟩
  | succ n ih =>
    simp only [iterate_succ_apply',comp_apply]
    change P (Q ((P ∘ Q)^[n] h)) = P (Q (P (R^[n] h))) ∧
      P (Q (P ((Q ∘ P)^[n] h))) = P (Q (P (R^[n] h))) ∧
      P (P (Q (P (R^[n] h)))) = P (Q (P (R^[n] h)))
    rw [ih.1,ih.2.1,ih.2.2]
    exact ⟨rfl,rfl,projection_idem p _ hp A⟩

theorem residual_quad (p f : Ω → ℝ) (hp : ∀ x,0<p x) (B : Ω → β) :
    pair p (f-refreshMap p B f) f = energy p B f := by
  rw [energy_pair]; exact residual_pair p f f hp B

theorem spin_resolvent (p : Ω → ℝ) (hp : ∀ x,0<p x) (h1 : ∑ x,p x=1)
    (A : Ω → α) (B : Ω → β) (hc : complementary A B) (h : Ω → ℝ)
    (hM : meanP p h=0) (hA : refreshMap p A h=h) (hn : pair p h h=1) (order : Bool) :
    let T := if order then (refreshMap p A ∘ refreshMap p B) else (refreshMap p B ∘ refreshMap p A)
    ∃ u : Ω → ℝ, refreshMap p A u=u ∧ pair p h u=energy p B u ∧
      iat p h T=2*energy p B u-1 ∧ 1 ≤ energy p B u*energy p B h ∧
      Summable (fun n : ℕ => pair p h (T^[n] h)) := by
  let P := refreshMap p A
  let Q := refreshMap p B
  let T := if order then (P ∘ Q) else (Q ∘ P)
  let R := marginalMap p A B
  obtain ⟨u,_,hU,hu,hs⟩ := marginal_resolvent p hp h1 A B hc h hM hA
  have pair_lag (n : ℕ) : pair p h (T^[n] h)=pair p h (R^[n] h) := by
    have z := projected_iterates p hp A B h hA n
    cases order with
    | true => exact congrArg (pair p h) z.1
    | false =>
      calc _ = pair p (P h) ((Q ∘ P)^[n] h) := congrArg (fun v => pair p v _) hA.symm
           _ = pair p h (P ((Q ∘ P)^[n] h)) := projection_symm p h _ hp A
           _ = _ := congrArg (pair p h) z.2.1
  have hsum : HasSum (fun n : ℕ => pair p h (T^[n] h)) (pair p h u) := by simpa only [pair_lag] using hs
  have res (k : Ω → ℝ) (hk : P k=k) :
      pair p h k=pair p (u-Q u) k := by
    rw [← hu,pair_sub_l,pair_sub_l]
    congr 1
    change pair p (P (Q (P u))) k=pair p (Q u) k
    rw [hU,projection_symm p _ k hp A,hk]
  have eu : pair p h u=energy p B u := (res u hU).trans (residual_quad p u hp B)
  have ret : iat p h T=2*energy p B u-1 := by
    have z := hsum.summable.sum_add_tsum_nat_add 1
    simp only [sum_range_one,Function.iterate_zero_apply] at z
    rw [hsum.tsum_eq,eu,hn] at z
    unfold iat
    linarith
  have cs := residual_cov_le p u h hp B
  change |pair p (u-Q u) h| ≤ _ at cs
  rw [← res h hA,hn,abs_one] at cs
  have hz := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr cs
  simp only [one_pow,mul_pow,Real.sq_sqrt (energy_nonneg p _ (fun x => (hp x).le) _)] at hz
  exact ⟨u,hU,eu,ret,hz,hsum.summable⟩
end PlaquetteGap
