import PlaquetteGap.TableCertificate
import PlaquetteGap.Parallel
noncomputable section
open Finset
namespace PlaquetteGap.Ising
open Square
def fullTable (j : Word) (b : Bool) (a : ℝ) := composeTables (halfTable j (!b) a) (halfTable j b a)

theorem full_entry (j : Word) (b : Bool) (a : ℝ) (u v : Side) :
    fullTable j b a u v = (64 + a^2*(component j b u v 2 : ℝ) + (a^2)^2*(component j b u v 4 : ℝ))/256 := by
  have he (b' : Bool) (s t : Side) : halfTable j b' a s t=
      (4+a*(hLin j b' s t : ℝ)+a^2*(hQuad j b' s t : ℝ))/16 := by
    simp only [halfTable,hLin,hQuad,Int.cast_mul,Int.cast_add,Int.cast_ofNat]; ring
  have eqn : fullTable j b a u v*256 =
      (component j b u v 0 : ℝ) + a*(component j b u v 1 : ℝ) +
        a^2*(component j b u v 2 : ℝ) + a^3*(component j b u v 3 : ℝ) + (a^2)^2*(component j b u v 4 : ℝ) := by
    simp only [fullTable,composeTables,he,component,Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_ofNat,
      sum_mul,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro k _
    ring
  obtain ⟨h0,h1,h3⟩ := (validTable j).1 b u v
  rw [h0,h1,h3] at eqn
  push_cast at eqn
  linarith only [eqn]

theorem full_moment (j : Word) (b : Bool) (a : ℝ) (u : Side) (g : Side → ℤ) :
    localAct (fullTable j b a) (fun v => (g v : ℝ)) u =
    (64*(∑ v,g v : ℤ) + a^2*(∑ v,component j b u v 2*g v : ℤ) +
      (a^2)^2*(∑ v,component j b u v 4*g v : ℤ))/256 := by
  unfold localAct
  simp only [full_entry,Int.cast_sum,Int.cast_mul]
  rw [eq_div_iff (by norm_num : (256:ℝ)≠0)]
  push_cast
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _; ring

theorem full_spin (j : Word) (b d : Bool) (a : ℝ) (u : Side) :
    localAct (fullTable j b a) (fun v => (bitSign d v : ℝ)) u =
      a^2/2*((bitSign d u : ℝ)+ if even j then (phase j b : ℝ)*(bitSign (!d) u : ℝ) else 0) := by
  rw [full_moment]
  obtain ⟨h₂,h₄⟩ := (validTable j).2.1 b u d
  have h₀ : ∑ v : Side,bitSign d v=0 := by cases d <;> decide
  rw [h₂,h₄,h₀]
  split_ifs <;> push_cast <;> ring

theorem full_product (j : Word) (b : Bool) (a : ℝ) (u : Side) (he : even j=true) :
    localAct (fullTable j b a) (fun v => (productSign v : ℝ)) u =
      (a^2*(2+a^2)*(phase j b : ℝ)+(a^2)^2*(productSign u : ℝ))/4 := by
  rw [full_moment]
  obtain ⟨h₂,h₄⟩ := (validTable j).2.2.1 b u
  have h₀ : ∑ v : Side,productSign v=0 := by decide
  rw [h₂,h₄,h₀]; simp only [he,if_true,Int.cast_zero,Int.cast_add,Int.cast_mul,Int.cast_ofNat]; ring

theorem full_tv (j : Word) (b : Bool) (a : ℝ) (ha : a^2≤1) (u v : Side) (g : Side → ℝ)
    (hg : ∀ y,0≤g y ∧ g y≤1) :
    |localAct (fullTable j b a) g u - localAct (fullTable j b a) g v| ≤
       if even j then a^2 else a^2/2 := by
  let z := a^2
  let cap : ℤ := if even j then 256 else 128
  have one (x y : Side) : localAct (fullTable j b a) g x-localAct (fullTable j b a) g y ≤
      z*(cap : ℝ)/256 := by
    let U (t : Bool) (k : Side) := component j b x k 2-component j b y k 2 +
      if t then component j b x k 4-component j b y k 4 else 0
    have atEnd (t : Bool) : (∑ k : Side, (U t k : ℝ)*g k) ≤ (cap : ℝ) := by
      have H := (validTable j).2.2.2 b x y t
      calc
        _ ≤ ∑ k : Side, ((max 0 (U t k) : ℤ) : ℝ) := by
          apply sum_le_sum; intro k _
          push_cast
          exact (mul_le_mul_of_nonneg_right (le_max_right 0 _) (hg k).1).trans
            (by simpa using mul_le_mul_of_nonneg_left (hg k).2 (le_max_left 0 (U t k : ℝ)))
        _ ≤ _ := by
          have hh : ∑ k : Side,max 0 (U t k) ≤ cap := H
          exact_mod_cast hh
    have repr : 256*(localAct (fullTable j b a) g x-localAct (fullTable j b a) g y) =
        z*((1-z)*(∑ k : Side,(U false k : ℝ)*g k) + z*(∑ k : Side,(U true k : ℝ)*g k)) := by
      simp only [localAct,full_entry,U,z,Bool.false_eq_true,if_false,if_true,Int.cast_add,Int.cast_sub,
        Int.cast_zero,← sum_sub_distrib,mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    have zpos : 0≤z := sq_nonneg _
    have h₀ := mul_le_mul_of_nonneg_left (atEnd false) (sub_nonneg.mpr ha)
    have h₁ := mul_le_mul_of_nonneg_left (atEnd true) zpos
    have h := mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) zpos
    linarith only [h,repr]
  have h := abs_le.mpr ⟨by linarith only [one v u],one u v⟩
  cases e : even j <;> simp [cap,e,z] at h ⊢ <;> linarith only [h]

end PlaquetteGap.Ising
