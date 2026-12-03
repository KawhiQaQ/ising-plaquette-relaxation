import PlaquetteGap.SpinPoisson
import PlaquetteGap.LocalGap
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

abbrev Face := Corner → Bool
def writeSpin (s : SpinState m) (i : Tile m) (c : Corner) (b : Bool) :=
  update s i (update (s i) c b)

theorem siteKey_write (i : Tile m) (c : Corner) (s : SpinState m) :
    siteKey (i,c) s = writeSpin s i c false := by
  funext j d
  by_cases hj : j=i <;> by_cases hd : d=c <;> simp [siteKey,mask,writeSpin,update_apply,hj,hd]

theorem write_twice (s : SpinState m) (i : Tile m) (c : Corner) (a b : Bool) :
    writeSpin (writeSpin s i c a) i c b = writeSpin s i c b := by simp [writeSpin, update_idem]

theorem restore_spin (s y : SpinState m) (i : Tile m) (c : Corner)
    (h : siteKey (i,c) s=siteKey (i,c) y) : writeSpin s i c (y i c) = y := by
  rw [siteKey_write,siteKey_write] at h
  funext j d
  have hd := congrFun (congrFun h j) d
  by_cases a : j=i <;> by_cases b : d=c <;> simp_all [writeSpin,update_apply]

theorem site_sum (s : SpinState m) (i : Tile m) (c : Corner) (F : SpinState m → ℝ) :
    (∑ y ∈ fiber (siteKey (i,c)) (siteKey (i,c) s), F y) = ∑ b : Bool,F (writeSpin s i c b) := by
  have h : fiber (siteKey (i,c)) (siteKey (i,c) s) = univ.image (writeSpin s i c) := by
    ext y
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image,exists_true_left]
    constructor
    · intro hh; exact ⟨y i c,restore_spin s y i c hh.symm⟩
    · rintro ⟨b,rfl⟩; rw [siteKey_write,siteKey_write,write_twice]
  rw [h,sum_image]
  intro a _ b _ he
  simpa [writeSpin] using congrFun (congrFun he i) c

theorem conditional_site (p f : SpinState m → ℝ) (hp : ∀ s, 0 < p s)
    (x : SpinState m) (i : Tile m) (c : Corner) (a : Face) :
    refresh (coordProb p i x) (Square.localKey c) (fun z => f (update x i z)) a =
      refresh p (siteKey (i,c)) f (update x i a) := by
  rw [Square.localKey,refresh_outside]
  unfold blockMean
  simp only [coordProb,← sum_div,div_div_div_cancel_right₀ (ne_of_gt
    (Finset.sum_pos (fun b (_ : b ∈ (univ : Finset Face)) => hp (update x i b)) univ_nonempty))]
  unfold refresh meanAt weightedSum mass
  rw [site_sum,site_sum]
  simp only [writeSpin,update_self,update_idem,div_mul_eq_mul_div,← sum_div]

theorem conditional_block (p f : SpinState m → ℝ) (hp : ∀ s, 0 < p s)
    (x : SpinState m) (i : Tile m) (a : Face) :
    refresh (coordProb p i x) (fun _ => ()) (fun z => f (update x i z)) a =
      blockMean p f i x := by
  simp [refresh,meanAt,mass,weightedSum,fiber,coordProb_sum p hp,blockMean]

theorem integrate_block (p f : SpinState m → ℝ) (hp : ∀ s, 0 < p s) (i : Tile m) :
    (∑ x, p x*blockMean p f i x) = ∑ x, p x*f x := by
  have h := centered_orthogonal p f hp (outside (fun _ => false) i) (fun _ => 1)
  simp only [mul_one,refresh_outside,mul_sub,sum_sub_distrib] at h
  linarith

theorem disintegrate_block (p f : SpinState m → ℝ) (hp : ∀ s, 0 < p s) (i : Tile m) :
    (∑ x, p x*energy (coordProb p i x) (fun _ => ()) (fun a => f (update x i a))) =
       energy p (outside (fun _ => false) i) f := by
  let G := fun s => (f s-blockMean p f i s)^2
  have h (x) : energy (coordProb p i x) (fun _ => ()) (fun a => f (update x i a)) =
      blockMean p G i x := by
    unfold energy
    rw [blockMean]
    simp only [G,conditional_block p f hp,blockMean_own]
  simp_rw [h]
  rw [integrate_block p G hp]
  simp only [G,energy,refresh_outside]

theorem disintegrate_site (p f : SpinState m → ℝ) (hp : ∀ s, 0 < p s) (i : Tile m) (c : Corner) :
    (∑ x, p x*energy (coordProb p i x) (Square.localKey c) (fun a => f (update x i a))) =
       energy p (siteKey (i,c)) f := by
  let G := fun s => (f s-refresh p (siteKey (i,c)) f s)^2
  have h (x) : energy (coordProb p i x) (Square.localKey c) (fun a => f (update x i a)) =
      blockMean p G i x := by simp only [energy,conditional_site p f hp,G,blockMean]
  simp_rw [h]
  exact integrate_block p G hp i

def tileRate (w K : ℝ) (e : Bool) :=
  Real.exp (-16*w) * (1024*Real.exp (if e then 4*K else 0))⁻¹

theorem tile_comparison (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (i : Tile m) (f : SpinState m → ℝ) :
    tileRate w K (unfrustrated J i) * energy (gibbs J K) (outside (fun _ => false) i) f ≤
      ∑ c : Corner, energy (gibbs J K) (siteKey (i,c)) f := by
  let p := gibbs J K
  have eqn (x : SpinState m) : coordProb p i x =
      boltzmann (fun a => potential J K (update x i a)) := funext (coordProb_exp (potential J K) i x)
  have h (x : SpinState m) :=
    Square.local_gap J K w hK hw hn i x (fun a => f (update x i a))
  let B := tileRate w K (unfrustrated J i)
  have he (x : SpinState m) : B*energy (coordProb p i x) (fun _ => ()) (fun a => f (update x i a)) ≤
      ∑ c,energy (coordProb p i x) (Square.localKey c) (fun a => f (update x i a)) := by
    rw [eqn]; exact h x
  calc
    _ = ∑ x, p x*(B*energy (coordProb p i x) (fun _ => ()) (fun a => f (update x i a))) := by
      rw [← disintegrate_block p f (gibbs_pos J K),mul_sum]
      exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ x, p x*(∑ c,energy (coordProb p i x) (Square.localKey c) (fun a => f (update x i a))) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x) (gibbs_pos J K x).le
    _ = _ := by
      simp_rw [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun c _ => disintegrate_site p f (gibbs_pos J K) i c
end PlaquetteGap.Ising
