import PlaquetteGap.TileMoves
import PlaquetteGap.OrderedScan
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

def requiredMoves (J : Couplings m) : Finset (TileMove m) :=
  univ.filter fun u => u.2.isSome || unfrustrated J u.1

private theorem required_form (J : Couplings m) (K : ℝ) (f : SpinState m → ℝ) :
    targetedForm J K (parityRate J 1) f =
      ∑ u ∈ requiredMoves J, energy (gibbs J K) (moveKey u) f := by
  let p := gibbs J K
  rw [requiredMoves,sum_filter,Fintype.sum_prod_type (fun u : TileMove m =>
    if (u.2.isSome || unfrustrated J u.1) = true then energy p (moveKey u) f else 0)]
  simp_rw [Fintype.sum_option]
  unfold targetedForm siteForm
  rw [Fintype.sum_prod_type (fun z : Site m => energy p (siteKey z) f),← sum_add_distrib]
  apply sum_congr rfl; intro i _
  cases h : unfrustrated J i <;> simp [parityRate,h,moveKey,p,add_comm]

private def siteMove (v : Site m) : TileMove m := (v.1,some v.2)

private theorem monochrome_fixes (J : Couplings m) (K : ℝ) (b : Bool) (s : List (Site m))
    (hc : ∀ j ∈ s,color j=b) (f : SpinState m → ℝ) (i : Site m) (hi : i ∈ s) :
    let y := orderedScan (gibbs J K) moveKey (s.map siteMove) f
    refreshMap (gibbs J K) (siteKey i) y=y := by
  induction s with
  | nil => simp at hi
  | cons j s ih =>
    let p := gibbs J K
    let z := orderedScan p moveKey (s.map siteMove) f
    let R := fun u => refreshMap p (siteKey u)
    change R i (R j z)=R j z
    by_cases eq : i=j
    · subst j; exact projection_idem p z (gibbs_pos J K) (siteKey i)
    · have old := (List.mem_cons.mp hi).resolve_left eq
      have hfix : R i z=z := ih (fun u h => hc u (List.mem_cons_of_mem _ h)) old
      have far : j ∉ neighborhood i := fun h => different_color_of_neighbor i j h
        ((hc i hi).trans (hc j (by simp)).symm)
      exact (site_maps_commute J K i j eq far z).trans (congrArg (R j) hfix)

private theorem monochrome_absorb (J : Couplings m) (K : ℝ) (b : Bool) (s : List (Site m))
    (hc : ∀ j ∈ s,color j=b) (f : SpinState m → ℝ) :
    refreshMap (gibbs J K) (colorKey b) (orderedScan (gibbs J K) moveKey (s.map siteMove) f) =
      refreshMap (gibbs J K) (colorKey b) f := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    let p := gibbs J K
    let z := orderedScan p moveKey (s.map siteMove) f
    have hh := color_absorbs_site p z (gibbs_pos J K) j
    rw [hc j (by simp)] at hh
    exact hh.trans (ih (fun u h => hc u (List.mem_cons_of_mem _ h)))

private theorem monochrome_kernel (J : Couplings m) (K : ℝ) (b : Bool) (s : List (Site m))
    (all : ∀ j, j ∈ s ↔ color j=b) (f : SpinState m → ℝ) :
    orderedScan (gibbs J K) moveKey (s.map siteMove) f = refreshMap (gibbs J K) (colorKey b) f := by
  let p := gibbs J K
  let y := orderedScan p moveKey (s.map siteMove) f
  have hc := fun j => (all j).mp
  have he := fixed_color p y (gibbs_pos J K) b
    (fun i hi => monochrome_fixes J K b s hc f i ((all i).mpr hi))
  exact he.symm.trans (monochrome_absorb J K b s hc f)

/-- Identifies the site-by-site product with the native parallel black/white
kernel, also when the extra tile updates follow the checkerboard pass. -/
theorem checkerboard_mixed_kernel (J : Couplings m) (K : ℝ) (black white : List (Site m))
    (hb : ∀ j,j ∈ black ↔ color j=false) (hw : ∀ j,j ∈ white ↔ color j=true)
    (tiles : List (Tile m)) (f : SpinState m → ℝ) :
    let extra := tiles.map (fun t => ((t,none) : TileMove m))
    orderedScan (gibbs J K) moveKey (black.map (fun j => (j.1,some j.2)) ++
      (white.map (fun j => (j.1,some j.2)) ++ extra)) f =
        sweep J K (orderedScan (gibbs J K) moveKey extra f) := by
  dsimp only
  rw [ordered_append,ordered_append]
  exact (monochrome_kernel J K false black hb _).trans
    (congrArg (refreshMap (gibbs J K) (colorKey false)) (monochrome_kernel J K true white hw _))

/-- Ordinary Rayleigh gap of the multiplicative reversibilization, 1 minus the
squared centered singular norm of one ordered pass. -/
def mixedSweepGap (J : Couplings m) (K : ℝ) (l : List (TileMove m)) :=
  let p := gibbs J K
  sInf {e : ℝ | ∃ f : SpinState m → ℝ, expect p f = 0 ∧ pair p f f = 1 ∧
    1 - pair p (orderedScan p moveKey l f) (orderedScan p moveKey l f) = e}

private theorem mixed_loss_nonneg (J : Couplings m) (K : ℝ) (l : List (TileMove m))
    (f : SpinState m → ℝ) : pair (gibbs J K) (orderedScan (gibbs J K) moveKey l f)
      (orderedScan (gibbs J K) moveKey l f) ≤ pair (gibbs J K) f f := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    have eqn := projection_loss (gibbs J K) (orderedScan (gibbs J K) moveKey l f)
      (gibbs_pos J K) (moveKey i)
    have h := energy_nonneg (gibbs J K) (orderedScan (gibbs J K) moveKey l f)
      (fun x => (gibbs_pos J K x).le) (moveKey i)
    simp only [orderedScan]; linarith

private theorem mixed_gap_test (J : Couplings m) (K : ℝ) (l : List (TileMove m))
    (i : Tile m) (c : Corner) :
    let y := orderedScan (gibbs J K) moveKey l (observable i c)
    mixedSweepGap J K l ≤ 1-pair (gibbs J K) y y := by
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro e ⟨f,_,h1,rfl⟩
    have h := mixed_loss_nonneg J K l f
    rw [h1] at h; linarith
  · exact ⟨_,spin_expectation J K i c,spin_unit J K i c,rfl⟩

/-- Any permutation of the required moves works, including black, white, then even tiles.
Optional once-per-pass odd-tile refreshes are allowed. -/
theorem parity_targeted_sweep (J : Couplings m) (K w : ℝ)
    (hK : 0 ≤ K) (hw : WeakBound J w) (hn : 0 ≤ w) (hmix : 4*Real.tanh (2*w)<1)
    (l : List (TileMove m)) (unique : l.Nodup) (cover : requiredMoves J ⊆ l.toFinset) :
    let c := (1-4*Real.tanh (2*w))*(Real.exp (-16*w)/1024)
    0 < c/(625+c) ∧ c/(625+c) ≤ mixedSweepGap J K l ∧ mixedSweepGap J K l ≤ 1 := by
  let p := gibbs J K
  let d := Real.exp (-16*w)/1024
  let c := (1-4*Real.tanh (2*w))*d
  have dc : 0 < c := mul_pos (sub_pos.mpr hmix) (by dsimp [d]; positivity)
  have dc' : 0 < 625+c := by linarith
  have localCover (i : Tile m) : d ≤ tileRate w K (unfrustrated J i) + parityRate J 1 i := by
    cases h : unfrustrated J i
    · simp [h,d,tileRate,parityRate,div_eq_mul_inv]
    · simp only [parityRate,h,ite_true]
      have t : 0 ≤ tileRate w K true := by unfold tileRate; positivity
      have bound := Real.exp_le_one_iff.mpr (show -16*w ≤ 0 by linarith)
      dsimp [d]; linarith
  let i₀ : Tile m := (0,0)
  let f₀ := observable i₀ (false,false)
  refine ⟨div_pos dc dc',?_,?_⟩
  · apply le_csInf
    · exact ⟨_,f₀,spin_expectation J K i₀ _,spin_unit J K i₀ _,rfl⟩
    · rintro e ⟨f,h0,h1,rfl⟩
      let y := orderedScan p moveKey l f
      have hy : expect p y=0 := (ordered_mean p (gibbs_pos J K) moveKey l f).trans h0
      have lower := targeted_form_lower J K w d (parityRate J 1) hK hw hn (by dsimp [d]; positivity) localCover y hy
      rw [required_form] at lower
      have ext := sum_le_sum_of_subset_of_nonneg (f := fun u => energy p (moveKey u) y) cover
        (fun u _ _ => energy_nonneg p y (fun x => (gibbs_pos J K x).le) _)
      have dl := ordered_detectability p (gibbs_pos J K) moveKey moveOverlap move_overlap_nonneg
        (move_commute J K w hw hn) 25 (by norm_num) (fun i => (move_overlap_row i).le)
        (fun i => (move_overlap_col i).le) l unique f
      have hh := (lower.trans ext).trans dl
      change c*pair p y y ≤ 25^2*(pair p f f-pair p y y) at hh
      change pair p f f=1 at h1
      rw [h1] at hh
      change c/(625+c) ≤ 1-pair p y y
      apply (div_le_iff₀ dc').2; linarith
  · exact (mixed_gap_test J K l i₀ (false,false)).trans
      (sub_le_self _ (pair_nonneg p _ (gibbs_pos J K)))

theorem missed_even_sweep (J : Couplings m) (K w : ℝ) (hK : 0 ≤ K)
    (hw : WeakBound J w) (hn : 0 ≤ w) (l : List (TileMove m)) (unique : l.Nodup)
    (i : Tile m) (hev : unfrustrated J i = true) (miss : (i,none) ∉ l)
    (single : (i,some (false,false)) ∈ l) :
    mixedSweepGap J K l ≤ 128 * Real.exp (16*w-4*K) := by
  let p := gibbs J K
  let f := observable i (false,false)
  let j : TileMove m := (i,some (false,false))
  let R := refreshMap p (moveKey j)
  let y := orderedScan p moveKey l f
  have fix (u : TileMove m) (hu : u ∈ l) (ne : u ≠ j) : refreshMap p (moveKey u) f=f := by
    apply Eq.symm; apply (energy_zero_iff p f (gibbs_pos J K) _).mp
    obtain ⟨t,_|c⟩ := u
    · have h : i ≠ t := fun e => miss (e ▸ hu)
      exact off_tile_spin_energy J K i t (false,false) h
    · apply zero_offsite
      intro eq; apply ne; simpa [j] using congrArg (fun v : Site m => (v.1,some v.2)) eq.symm
  have test := ordered_single_test p (gibbs_pos J K) moveKey l unique j f fix
  rw [if_pos single] at test
  change pair p f y=pair p f (R f) at test
  have idem : R (R f)=R f := projection_idem p f (gibbs_pos J K) (moveKey j)
  have proj := projection_symm p f (R f) (gibbs_pos J K) (moveKey j)
  change pair p (R f) (R f)=pair p f (R (R f)) at proj
  rw [idem] at proj
  have h := projection_loss p f (gibbs_pos J K) (moveKey j)
  have unit : pair p f f=1 := spin_unit J K i _
  change pair p f f=energy p (siteKey (i,(false,false))) f + pair p (R f) (R f) at h
  rw [unit,proj,←test] at h
  have diff := pair_nonneg p (f-y) (gibbs_pos J K)
  rw [pair_sub_l,pair_sub_r,pair_sub_r,pair_comm p y f,unit] at diff
  have cost := even_spinForm J K w hK hw hn i (false,false) hev
  rw [spinForm] at cost
  change energy p (siteKey (i,(false,false))) f ≤ _ at cost
  apply (mixed_gap_test J K l i (false,false)).trans
  change 1-pair p y y ≤ _
  linarith

end PlaquetteGap.Ising
