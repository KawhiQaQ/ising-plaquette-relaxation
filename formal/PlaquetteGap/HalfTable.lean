import PlaquetteGap.ProductLaw
noncomputable section
open Finset
namespace PlaquetteGap.Ising
open Square
variable {m : ℕ} [NeZero m]

def signProduct (b c : Bool) := decide (b=c)
theorem spin_product (b c : Bool) : spin (signProduct b c)=spin b*spin c := by
  cases b <;> cases c <;> norm_num [signProduct,spin]

theorem binary_law (t : ℝ) (v : Bool) :
    boltzmann (fun b => t*spin b) v=(1+spin v*Real.tanh t)/2 := by
  cases v <;> simp [boltzmann,partition,Fintype.sum_bool,spin,Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq,Real.cosh_eq] <;> field_simp <;> ring

theorem binary_field (K : ℝ) (h₁ h₂ : Bool) :
    Real.tanh (K*(spin h₁+spin h₂))=(spin h₁+spin h₂)*Real.tanh (2*K)/2 := by
  cases h₁ <;> cases h₂ <;> simp only [spin,Bool.false_eq_true,if_false,if_true]
  · rw [show K*(-1+-1)= -(2*K) by ring,Real.tanh_neg]; ring
  · rw [show K*(-1+1)=0 by ring,Real.tanh_zero]; ring
  · rw [show K*(1+-1)=0 by ring,Real.tanh_zero]; ring
  · rw [show K*(1+1)=2*K by ring]; ring

def firstSign (j : Word) (b : Bool) (u : Side) : Bool × Bool :=
  (signProduct (view j (false,false)) u.1,signProduct (view j (true,b)) u.2)
def secondSign (j : Word) (b : Bool) (u : Side) : Bool × Bool :=
  (signProduct (view j (true,!b)) u.1,signProduct (view j (false,true)) u.2)
def fieldI (s : Side) := signed s.1+signed s.2

theorem fieldCast (s : Side) : (fieldI s : ℝ)=spin s.1+spin s.2 := by simp [fieldI,spin_signed]

theorem energy_decompose (J : Couplings m) (i : Tile m) (b : Bool) (u v : Side) :
    localInteraction J i (assemble b v u) =
      (fieldI (firstSign (pattern J i) b u) : ℝ)*spin v.1 +
      (fieldI (secondSign (pattern J i) b u) : ℝ)*spin v.2 := by
  cases b <;> simp [fieldCast,firstSign,secondSign,spin_product,pattern,view_compose,Fintype.sum_bool,
    localInteraction,assemble] <;> ring

theorem boltzmann_separate (A B : Bool → ℝ) (v : Side) :
    boltzmann (fun u : Side => A u.1+B u.2) v = boltzmann A v.1*boltzmann B v.2 := by
  unfold boltzmann partition
  rw [Fintype.sum_prod_type]
  simp only [Real.exp_add,← mul_sum,← sum_mul]
  ring

def halfTable (j : Word) (b : Bool) (a : ℝ) (u v : Side) :=
  (2+a*(fieldI (firstSign j b u) : ℝ)*(signed v.1 : ℝ))*
  (2+a*(fieldI (secondSign j b u) : ℝ)*(signed v.2 : ℝ))/16

theorem half_table (J : Couplings m) (K : ℝ) (i : Tile m) (b : Bool) (u v : Side) :
    half J K i b u v=halfTable (pattern J i) b (Real.tanh (2*K)) u v := by
  unfold half
  simp_rw [energy_decompose,mul_add,← mul_assoc]
  rw [boltzmann_separate (fun v => K*(fieldI (firstSign (pattern J i) b u) : ℝ)*spin v)
    (fun v => K*(fieldI (secondSign (pattern J i) b u) : ℝ)*spin v),binary_law,binary_law]
  simp only [halfTable,fieldCast,binary_field,spin_signed]
  ring
end PlaquetteGap.Ising
