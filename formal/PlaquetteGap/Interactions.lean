import PlaquetteGap.Model
import PlaquetteGap.Tilt

noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
def WeakBound (J : Couplings m) (w : ℝ) := ∀ t b, |J.right t b| ≤ w ∧ |J.down t b| ≤ w

theorem spin_abs (b : Bool) : |spin b|=1 := by cases b <;> norm_num [spin]

theorem interface_abs (J : Couplings m) (w : ℝ) (hw : WeakBound J w)
    (d t a b) : |interfaceEnergy J d t a b| ≤ 2*w := by
  cases d <;> simp only [interfaceEnergy,Bool.false_eq_true,if_false,if_true]
  all_goals
    apply (abs_sum_le_sum_abs _ _).trans
    simp_rw [abs_mul,spin_abs,mul_one]
  · calc _ ≤ ∑ _ : Bool, w := sum_le_sum fun i _ => (hw t i).1
         _ = _ := by simp
  · calc _ ≤ ∑ _ : Bool, w := sum_le_sum fun i _ => (hw t i).2
         _ = _ := by simp

def stepPerm (m : ℕ) (d : Bool) : Equiv.Perm (Tile m) where
  toFun := stepTile d
  invFun t := if d then (t.1-1,t.2) else (t.1,t.2-1)
  left_inv := by intro t; cases d <;> simp [stepTile,south,east]
  right_inv := by intro t; cases d <;> simp [stepTile,south,east]

theorem sum_incoming (d : Bool) (i : Tile m) (b : ℝ) :
    (∑ t : Tile m, if stepTile d t = i then b else 0) = b := by
  classical
  calc
    _ = ∑ t : Tile m, (if t=i then b else 0) :=
      Equiv.sum_comp (stepPerm m d) (fun t => if t=i then b else 0)
    _ = _ := by simp

def incidentEnergy (J : Couplings m) (i : Tile m) (s : SpinState m) : ℝ :=
  ∑ t, ∑ d : Bool, if t=i ∨ stepTile d t=i then
    interfaceEnergy J d t (s t) (s (stepTile d t)) else 0

theorem incident_abs (J : Couplings m) (w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (i : Tile m) (s : SpinState m) : |incidentEnergy J i s| ≤ 8*w := by
  unfold incidentEnergy
  calc
    _ ≤ ∑ t, ∑ d : Bool, ((if t=i then 2*w else 0)+(if stepTile d t=i then 2*w else 0)) := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro t _
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum; intro d _
      have h := interface_abs J w hw d t (s t) (s (stepTile d t))
      by_cases hx : t=i
      · subst t; by_cases hy : stepTile d i=i <;> simp [hy] at h ⊢ <;> linarith
      · by_cases hy : stepTile d t=i <;> simp [hx,hy] at h ⊢ <;> linarith
    _ = _ := by
      rw [sum_comm]
      simp_rw [sum_add_distrib, sum_incoming]
      simp; ring

def farEnergy (J : Couplings m) (K : ℝ) (i : Tile m) (s : SpinState m) : ℝ :=
  ∑ t, ((if t=i then 0 else K*localInteraction J t (s t)) +
    ∑ d : Bool, if t=i ∨ stepTile d t=i then 0 else interfaceEnergy J d t (s t) (s (stepTile d t)))

theorem decompose (J : Couplings m) (K : ℝ) (i : Tile m) (s : SpinState m) :
    potential J K s = K*localInteraction J i (s i) + incidentEnergy J i s + farEnergy J K i s := by
  classical
  have hi : K*localInteraction J i (s i) =
      ∑ t : Tile m, if t=i then K*localInteraction J t (s t) else 0 := by simp
  rw [hi]
  unfold potential farEnergy incidentEnergy externalInteraction
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  have hE : (∑ d : Bool, interfaceEnergy J d t (s t) (s (stepTile d t))) =
      (∑ d : Bool, if t=i ∨ stepTile d t=i then interfaceEnergy J d t (s t) (s (stepTile d t)) else 0) +
      (∑ d : Bool, if t=i ∨ stepTile d t=i then 0 else interfaceEnergy J d t (s t) (s (stepTile d t))) := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro d _; split <;> simp_all
  rw [hE]; split <;> simp_all <;> ring

theorem far_update (J : Couplings m) (K : ℝ) (i : Tile m) (s : SpinState m) (a : Corner → Bool) :
    farEnergy J K i (update s i a) = farEnergy J K i s := by
  unfold farEnergy
  apply sum_congr rfl; intro t _
  by_cases h : t=i
  · simp [h]
  · simp only [h,if_false,false_or,update_of_ne h]
    congr 1
    apply sum_congr rfl; intro d _
    by_cases he : stepTile d t=i <;> simp [he,update_of_ne]

/-- The actual finite torus conditioned on all spins outside one tile. -/
theorem local_law (J : Couplings m) (K : ℝ) (i : Tile m) (s : SpinState m) :
    boltzmann (fun a => potential J K (update s i a)) =
      boltzmann (fun a => K*localInteraction J i a + incidentEnergy J i (update s i a)) := by
  have h : (fun a => potential J K (update s i a)) = (fun a =>
      K*localInteraction J i a + incidentEnergy J i (update s i a) + farEnergy J K i s) := by
    funext a; rw [decompose J K i,far_update,update_self]
  rw [h]; exact boltzmann_add_const _ _

theorem local_poincare {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    (J : Couplings m) (K w : ℝ) (hw : WeakBound J w) (hn : 0 ≤ w)
    (i : Tile m) (s : SpinState m) (key : α → (Corner → Bool) → κ)
    (d : ℝ) (hd : 0 ≤ d)
    (isolated : ∀ f, d*energy (boltzmann (fun a => K*localInteraction J i a)) (fun _ => ()) f ≤
      ∑ j, energy (boltzmann (fun a => K*localInteraction J i a)) (key j) f) (f) :
    Real.exp (-16*w)*d*energy (boltzmann (fun a => potential J K (update s i a))) (fun _ => ()) f ≤
      ∑ j, energy (boltzmann (fun a => potential J K (update s i a))) (key j) f := by
  rw [local_law]
  convert tilted_poincare (fun a => K*localInteraction J i a)
    (fun a => incidentEnergy J i (update s i a)) f key d (8*w) hd
    (fun a => incident_abs J w hw hn i _) isolated using 1 <;> ring_nf
end PlaquetteGap.Ising
