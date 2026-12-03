import PlaquetteGap.ExactIAT
import PlaquetteGap.SweepGap
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
open Square
variable {m : ℕ} [NeZero m]
def largestMode (J : Couplings m) (K : ℝ) := if hasEven J then zK K else zK K/2

theorem side_lift_injective (b : Bool) : Injective (liftSide (m := m) b) := by
  intro f g h
  funext x
  have he := congrFun h (writeSide b (fun _ _ => false) x)
  simpa only [liftSide,(read_writeSide b _ x).1] using he

set_option maxHeartbeats 1500000 in
theorem spectrum_ceiling (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool)
    (f : SpinState m → ℝ) (hf : f≠0) (a : ℝ)
    (H : centeredMarginal (gibbs J K) (colorKey (!b)) (colorKey b) f=a • f) :
    a≤largestMode J K := by
  let p := gibbs J K
  let P := refreshMap p (colorKey (!b))
  let R := sideMarginal J K b
  let T := centeredMarginal p (colorKey (!b)) (colorKey b)
  let M := fun i => fullTable (pattern J i) b (aK K)
  have nn : 0≤largestMode J K := by
    unfold largestMode; split <;> linarith [(z_range K).1]
  by_cases ha : a=0
  · simpa [ha] using nn
  have hmean := mean_centeredMarginal p (gibbs_pos J K) (gibbs_sum J K) (colorKey (!b)) (colorKey b) f
  rw [H,mean_smul] at hmean
  have hm := (mul_eq_zero.mp hmean).resolve_left ha
  have act : R f=a • f := by
    change R f-(fun _ => meanP p f)=a • f at H
    simpa only [hm,show (fun _ : SpinState m => (0:ℝ))=0 from rfl,sub_zero] using H
  have ran : P f=f := by
    have H' := congrArg P act
    rw [map_smul] at H'
    have qid : P (R f)=R f := projection_idem p _ (gibbs_pos J K) (colorKey (!b))
    rw [qid,act] at H'
    exact (smul_right_injective _ ha) H'.symm
  obtain ⟨g,e⟩ := fixed_lift p b f ran
  have lifted : parallel M g=a • g := by
    apply side_lift_injective b
    calc
      _ = R f := by rw [e]; exact (full_lift J K hj b g).symm
      _ = _ := act.trans (by rw [e]; rfl)
  have nonconst : ∃ i : Tile m,0<osc g i := by
    by_contra! h
    let x₀ : Tile m → Side := fun _ => (false,false)
    have he : g=fun _ => g x₀ := funext fun x => eq_of_osc_zero g (fun i => le_antisymm (h i) (osc_nonneg _ _)) x x₀
    have fconst : f=fun _ => g x₀ := e.trans (by rw [he]; rfl)
    have hh := (congrArg (meanP p) fconst).trans (mean_constant p (gibbs_sum J K) _)
    exact hf (fconst.trans (by rw [← hh,hm]; rfl))
  obtain ⟨i,hi⟩ := nonconst
  let cap := fun j => if unfrustrated J j then zK K else zK K/2
  have tv (j : Tile m) (u v : Side) (G : Side → ℝ) (hG : ∀ y,0≤G y ∧ G y≤1) : |localAct (M j) G u-localAct (M j) G v| ≤ cap j := by
    simpa only [M,cap,parity_model,zK] using full_tv (pattern J j) b (aK K) (z_range K).2.le u v G hG
  have bound := parallel_coord M (fun j => full_pos J K j b) (fun j => full_rows J K j b) cap tv g i
  obtain ⟨x,s,hx⟩ := osc_attain g i
  have z := (osc_bounds (parallel M g) i x s).trans bound
  rw [lifted] at z
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,← hx] at z
  have H' := (le_abs_self a).trans (le_of_mul_le_mul_right z hi)
  have has : unfrustrated J i=true → hasEven J=true := fun h => decide_eq_true ⟨i,h⟩
  apply H'.trans
  cases e : unfrustrated J i with
  | true => simp [cap,e,largestMode,has e]
  | false =>
    cases h : hasEven J <;> simp only [cap,e,largestMode,h,Bool.false_eq_true,if_true,if_false] <;>
      linarith [(z_range K).1]

theorem sweep_norm_eq (J : Couplings m) (K : ℝ) (f : SpinState m → ℝ) (hf : meanP (gibbs J K) f=0) :
    let p := gibbs J K
    pair p (sweep J K f) (sweep J K f) = pair p f (centeredMarginal p (colorKey true) (colorKey false) f) := by
  dsimp only
  rw [marginal_pair _ (gibbs_pos J K),hf,zero_mul,sub_zero]; rfl

theorem single_mode_exists (J : Couplings m) (K : ℝ) (hj : noWeak J) :
    let p := gibbs J K
    ∃ f : SpinState m → ℝ,f≠0 ∧ meanP p f=0 ∧ refreshMap p (colorKey true) f=f ∧
      sideMarginal J K false f=largestMode J K • f := by
  let p := gibbs J K
  have keep (i : Tile m) (d : Bool) : refreshMap p (colorKey true) (localSpin i false d)=localSpin i false d := by
    simpa only [localSpin,shade_side,Bool.not_false] using keeps_spin p (gibbs_pos J K) i (sideCorner false d)
  cases hv : hasEven J with
  | false =>
    let i : Tile m := (0,0)
    have he : unfrustrated J i=false := by
      cases h : unfrustrated J i
      · rfl
      · have q : hasEven J=true := decide_eq_true ⟨i,h⟩; simp_all
    let h := localSpin i false false
    refine ⟨h,?_,spin_expectation J K i _,keep i false,?_⟩
    · intro eqn
      have hh := congrFun eqn (fun _ _ => true)
      norm_num [h,localSpin,observable,spin] at hh
    · simpa only [largestMode,hv,he,Bool.false_eq_true,if_false,zero_smul,add_zero]
        using spin_action J K hj false false i
  | true =>
    obtain ⟨i,hi⟩ : ∃ i,unfrustrated J i=true := of_decide_eq_true hv
    let h := localSpin i false false
    let g := localSpin i false true
    let e := (phase (pattern J i) false : ℝ)
    refine ⟨h+e • g,?_,?_,?_,?_⟩
    · intro hz
      have h₁ := congrFun hz (fun _ _ => true)
      have h₂ := congrFun hz (fun _ c => c.1)
      simp [h,g,localSpin,sideCorner,observable,spin] at h₁ h₂
      linarith
    · have h₁ : meanP p h=0 := spin_expectation J K i _
      have h₂ : meanP p g=0 := spin_expectation J K i _
      change (meanMap p (h+e • g)) (fun _ _ => false)=0
      rw [map_add,map_smul]; change meanP p h+e*meanP p g=0; simp [h₁,h₂]
    · rw [map_add,map_smul,keep,keep]
    · simpa only [largestMode,hv,if_true,h,g,e,Bool.not_false] using spin_slow_mode J K hj false false i hi

theorem exact_checkerboard_gap (J : Couplings m) (K : ℝ) (hj : noWeak J) :
    checkerboardGap J K=1-largestMode J K := by
  let p := gibbs J K
  let q := largestMode J K
  let T := centeredMarginal p (colorKey true) (colorKey false)
  let E := {d : ℝ | ∃ f : SpinState m → ℝ,expect p f=0 ∧ pair p f f=1 ∧
    1-pair p (sweep J K f) (sweep J K f)=d}
  have symm (f g : SpinState m → ℝ) : pair p ((-T) f) g=pair p f ((-T) g) := by
    have h := marginal_symmetric p (gibbs_pos J K) (colorKey true) (colorKey false) f g
    change pair p (-(T f)) g=pair p f (-(T g))
    simpa [pair,T] using congrArg Neg.neg h
  have low : 1-q ∈ lowerBounds E := by
    rintro d ⟨f,h0,h1,rfl⟩
    have ev (v : SpinState m → ℝ) (hv : v≠0) (l : ℝ) (hl : (-T) v=l • v) : -q≤l := by
      have he : T v=(-l) • v := by
        change -(T v)=l • v at hl
        rw [neg_smul,← hl,neg_neg]
      linarith only [spectrum_ceiling J K hj false v hv (-l) he]
    have z := weighted_spectral_lower p (gibbs_pos J K) (-T) symm (-q) ev f
    have eqn : pair p f ((-T) f) = -pair p f (T f) := by simp [pair]
    rw [h1,eqn,mul_one] at z
    rw [sweep_norm_eq J K f h0]
    change 1-q ≤ 1-pair p f (T f)
    linarith
  obtain ⟨f,hf,hm,_,ha⟩ := single_mode_exists J K hj
  change meanP p f=0 at hm
  let n := Real.sqrt (pair p f f)
  have pos : 0<pair p f f := lt_of_le_of_ne (pair_nonneg p f (gibbs_pos J K)) (Ne.symm fun h => hf ((pair_zero_iff p f (gibbs_pos J K)).mp h))
  have hn : 0<n := Real.sqrt_pos.mpr pos
  let g := n⁻¹ • f
  have hmean : meanP p g=0 := by simp [g,mean_smul,hm]
  have unit : pair p g g=1 := by
    dsimp only [g]; rw [pair_scale_r,pair_comm,pair_scale_r]
    have h : n^2=pair p f f := Real.sq_sqrt pos.le
    rw [← h]; field_simp
  have heig : T f=q • f := by
    change sideMarginal J K false f-(fun _ => meanP p f)=q • f
    rw [hm,ha]; exact sub_zero _
  have act : T g=q • g := by dsimp only [g]; rw [map_smul,heig,smul_comm]
  have mem : 1-q ∈ E := by
    refine ⟨g,hmean,unit,?_⟩
    rw [sweep_norm_eq J K g hmean]
    change 1-pair p g (T g)=1-q
    rw [act,pair_scale_r,unit,mul_one]
  exact le_antisymm (csInf_le (show BddBelow E from ⟨_,low⟩) mem) (le_csInf ⟨_,mem⟩ low)
end PlaquetteGap.Ising
