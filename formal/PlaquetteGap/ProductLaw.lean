import PlaquetteGap.Colors
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]
abbrev Side := Bool × Bool
def sideAt (b : Bool) (a : Face) : Side := (a (false,b),a (true,!b))
def assemble (b : Bool) (u v : Side) : Face := fun c =>
  if c.1 then (if c.2=b then v.2 else u.2) else (if c.2=b then u.1 else v.1)
theorem side_assemble (b : Bool) (u v : Side) : sideAt b (assemble b u v)=u ∧ sideAt (!b) (assemble b u v)=v := by
  cases b <;> simp [sideAt,assemble]
theorem assemble_side (b : Bool) (a : Face) : assemble b (sideAt b a) (sideAt (!b) a)=a := by
  funext ⟨x,y⟩; cases b <;> cases x <;> cases y <;> rfl
def readSide (b : Bool) (s : SpinState m) := fun i => sideAt b (s i)
def writeSide (b : Bool) (s : SpinState m) (v : Tile m → Side) : SpinState m :=
  fun i => assemble b (v i) (sideAt (!b) (s i))
theorem read_writeSide (b : Bool) (s : SpinState m) (v : Tile m → Side) :
    readSide b (writeSide b s v)=v ∧ readSide (!b) (writeSide b s v)=readSide (!b) s := by
  exact ⟨funext fun i => (side_assemble b _ _).1,funext fun i => (side_assemble b _ _).2⟩
theorem colorKey_iff (b : Bool) (s t : SpinState m) :
    colorKey b s=colorKey b t ↔ readSide (!b) s=readSide (!b) t := by
  constructor
  · intro h
    funext i
    have he := congrArg (sideAt (!b)) (congrFun h i)
    cases b <;> simpa [colorKey,mask,color,sideAt,readSide] using he
  · intro h
    funext i ⟨x,y⟩
    have hi := congrFun h i
    have h₁ := congrArg Prod.fst hi
    have h₂ := congrArg Prod.snd hi
    cases b <;> cases x <;> cases y <;> simp_all [readSide,sideAt,colorKey,mask,color]

theorem sum_color (b : Bool) (s : SpinState m) (f : SpinState m → ℝ) :
    (∑ y ∈ fiber (colorKey b) (colorKey b s),f y) = ∑ v : Tile m → Side, f (writeSide b s v) := by
  have hh : fiber (colorKey b) (colorKey b s) = univ.image (writeSide b s) := by
    ext y
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image,exists_true_left,colorKey_iff]
    constructor
    · intro h
      refine ⟨readSide b y,funext fun i => ?_⟩
      change assemble b (sideAt b (y i)) (readSide (!b) s i)=y i
      rw [← h]; exact assemble_side b _
    · rintro ⟨v,rfl⟩; exact (read_writeSide b s v).2
  rw [hh,sum_image]
  intro v _ u _ h
  exact (read_writeSide b s v).1.symm.trans ((congrArg (readSide b) h).trans (read_writeSide b s u).1)

def noWeak (J : Couplings m) := ∀ i c,J.right i c=0 ∧ J.down i c=0
theorem isolated_potential (J : Couplings m) (K : ℝ) (hJ : noWeak J) (s : SpinState m) :
    potential J K s=∑ i,K*localInteraction J i (s i) := by
  simp [potential,externalInteraction,interfaceEnergy,(fun i c => (hJ i c).1),(fun i c => (hJ i c).2)]

def half (J : Couplings m) (K : ℝ) (i : Tile m) (b : Bool) (u : Side) (v : Side) :=
  boltzmann (fun z => K*localInteraction J i (assemble b z u)) v

def parallel {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] (P : V → S → S → ℝ) (f : (V → S) → ℝ) (x : V → S) :=
  ∑ y : V → S, (∏ i,P i (x i) (y i))*f y
def liftSide (b : Bool) (f : (Tile m → Side) → ℝ) := fun s => f (readSide b s)

theorem half_refresh (J : Couplings m) (K : ℝ) (hj : noWeak J) (b : Bool) (f : (Tile m → Side) → ℝ) :
    refreshMap (gibbs J K) (colorKey b) (liftSide b f) =
      liftSide (!b) (parallel (fun i => half J K i b) f) := by
  funext x
  change refresh (gibbs J K) (colorKey b) (liftSide b f) x = _
  unfold refresh meanAt weightedSum mass
  rw [sum_color,sum_color]
  let A := fun i v => K*localInteraction J i (assemble b v (sideAt (!b) (x i)))
  have raw (v) : Real.exp (potential J K (writeSide b x v))=∏ i,Real.exp (A i (v i)) := by
    rw [isolated_potential J K hj,Real.exp_sum]; rfl
  have obs (v) : liftSide b f (writeSide b x v)=f v := congrArg f (read_writeSide b x v).1
  have den : (∑ v : Tile m → Side,∏ i,Real.exp (A i (v i))) = ∏ i,partition (A i) :=
    (Fintype.prod_sum (fun i v => Real.exp (A i v))).symm
  have pos : ∑ s, Real.exp (potential J K s) ≠ 0 := (partition_pos (potential J K)).ne'
  simp only [gibbs,raw,obs,div_mul_eq_mul_div,← sum_div,div_div_div_cancel_right₀ pos,den]
  change (∑ v, (∏ i,Real.exp (A i (v i)))*f v)/(∏ i,partition (A i)) =
      ∑ v, (∏ i, boltzmann (A i) (v i))*f v
  simp only [boltzmann,prod_div_distrib,div_mul_eq_mul_div,← sum_div]

theorem lift_fixed (p : SpinState m → ℝ) (hp : ∀ x,0<p x) (b : Bool) (f : (Tile m → Side) → ℝ) :
    refreshMap p (colorKey (!b)) (liftSide b f)=liftSide b f := by
  have key (x : SpinState m) : readSide b (colorKey (!b) x)=readSide b x := by
    funext i
    cases b <;> simp [readSide,sideAt,colorKey,mask,color]
  have he (x) := refresh_constant_on p hp (colorKey (!b)) (liftSide b f) x
  have eqn (x : SpinState m) : liftSide b f (colorKey (!b) x)=liftSide b f x := congrArg f (key x)
  simp_rw [eqn] at he
  exact funext he

theorem fixed_lift (p : SpinState m → ℝ) (b : Bool) (f : SpinState m → ℝ)
    (hf : refreshMap p (colorKey (!b)) f=f) : ∃ v,f=liftSide b v := by
  let build (v : Tile m → Side) := writeSide b (fun _ _ => false) v
  refine ⟨fun v => f (build v),funext fun x => ?_⟩
  have he : colorKey (!b) x=colorKey (!b) (build (readSide b x)) := by
    apply (colorKey_iff ..).2
    simpa only [Bool.not_not] using (read_writeSide b (fun _ _ => false) (readSide b x)).1.symm
  have hx := congrArg (meanAt p f (colorKey (!b))) he
  change refreshMap p (colorKey (!b)) f x=refreshMap p (colorKey (!b)) f _ at hx
  rwa [hf] at hx
end PlaquetteGap.Ising
