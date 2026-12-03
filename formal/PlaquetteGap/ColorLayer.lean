import PlaquetteGap.Bonds
noncomputable section
open Function Finset
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

theorem site_fixes_color (p f : SpinState m → ℝ) (hp : ∀ x,0<p x) (i : Site m) :
    refreshMap p (siteKey i) (refreshMap p (colorKey (color i)) f) = refreshMap p (colorKey (color i)) f := by
  let B := colorKey (m := m) (color i)
  let g := refreshMap p B f
  have he (x : SpinState m) : g (siteKey i x)=g x := congrArg (meanAt p f B) (congrFun (key_absorb i) x)
  have hh (x) := refresh_constant_on p hp (siteKey i) g x
  simp_rw [he] at hh
  exact funext hh

theorem color_absorbs_site (p f : SpinState m → ℝ) (hp : ∀ x,0<p x) (i : Site m) :
    refreshMap p (colorKey (color i)) (refreshMap p (siteKey i) f) = refreshMap p (colorKey (color i)) f := by
  let P := refreshMap p (colorKey (color i))
  let R := refreshMap p (siteKey i)
  have h (u : SpinState m → ℝ) : pair p (P (R f)) u =pair p (P f) u := by
    rw [projection_symm p _ u hp,projection_symm p _ _ hp,site_fixes_color p _ hp,← projection_symm p _ u hp]
  apply sub_eq_zero.mp
  apply (pair_zero_iff p _ hp).mp
  rw [pair_sub_l,h,sub_self]

theorem single_invariant (p f : SpinState m → ℝ) (i : Site m) (h : refreshMap p (siteKey i) f=f)
    (x : SpinState m) (b : Bool) : f (write x i b)=f x := by
  have eqk : siteKey i (write x i b)=siteKey i x := by
    rcases i with ⟨t,c⟩; simp only [siteKey_write,write,write_twice]
  have z := congrArg (meanAt p f (siteKey i)) eqk
  change refreshMap p (siteKey i) f (write x i b)=refreshMap p (siteKey i) f x at z
  rwa [h] at z

theorem fixed_color (p f : SpinState m → ℝ) (hp : ∀ x,0<p x) (b : Bool)
    (fixed : ∀ i : Site m,color i=b → refreshMap p (siteKey i) f=f) :
    refreshMap p (colorKey b) f=f := by
  have key (x : SpinState m) : f (colorKey b x)=f x := by
    let mix (s : Finset (Site m)) : SpinState m := fun t c => if (t,c) ∈ s then false else x t c
    have step (s : Finset (Site m)) (hs : ∀ i∈s,color i=b) : f (mix s)=f x := by
      induction s using Finset.induction_on with
      | empty => simp [mix]
      | @insert i s hi ih =>
        have he : mix (insert i s)=write (mix s) i false := by
          funext t c
          rw [read_write (mix s) i (t,c)]
          by_cases h : (t,c)=i <;> simp [mix,h]
        rw [he,single_invariant p f i (fixed i (hs i (mem_insert_self ..)))]
        exact ih fun v hv => hs v (mem_insert_of_mem hv)
    have h := step (univ.filter (fun j => color j=b)) (fun i hi => (mem_filter.mp hi).2)
    have eqk : colorKey b x = mix (univ.filter (fun j => color j=b)) := by
      funext t c; simp [colorKey,mask,mix]
    exact (congrArg f eqk).trans h
  have he (x) := refresh_constant_on p hp (colorKey b) f x
  simp_rw [key] at he
  exact funext he
end PlaquetteGap.Ising
