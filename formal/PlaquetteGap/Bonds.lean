import PlaquetteGap.Colors
noncomputable section
open Finset Function
namespace PlaquetteGap.Ising
variable {m : ℕ} [NeZero m]

def stepSite (d : Bool) (i : Site m) : Site m :=
  let (t,(r,c)) := i
  if d then (if r then south t else t,!r,c) else (if c then east t else t,r,!c)
def bondValue (J : Couplings m) (K : ℝ) (d : Bool) (i : Site m) :=
  let (t,(r,c)) := i
  if d then (if r then J.down t c else K*spin (J.vertical t c))
  else (if c then J.right t r else K*spin (J.horizontal t r))
def bondTerm (J : Couplings m) (K : ℝ) (d : Bool) (i : Site m) (s : SpinState m) :=
  bondValue J K d i * observable i.1 i.2 s * observable (stepSite d i).1 (stepSite d i).2 s

theorem potential_bonds (J : Couplings m) (K : ℝ) (s : SpinState m) :
    potential J K s = ∑ i : Site m,∑ d : Bool,bondTerm J K d i s := by
  rw [Fintype.sum_prod_type (fun i : Site m => ∑ d : Bool,bondTerm J K d i s)]
  apply sum_congr rfl
  intro t _
  simp [localInteraction,externalInteraction,stepTile,bondTerm,bondValue,stepSite,observable,
    interfaceEnergy,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem step_color (d : Bool) (i : Site m) : color (stepSite d i)= !(color i) := by
  rcases i with ⟨t,r,c⟩; cases d <;> cases r <;> cases c <;> rfl

def sitePerm (m : ℕ) (d : Bool) : Equiv.Perm (Site m) where
  toFun := stepSite d
  invFun i := let (t,(r,c)) := i
              if d then (if r then t else ((t.1-1),t.2),!r,c)
              else (if c then t else (t.1,t.2-1),r,!c)
  left_inv := by rintro ⟨t,r,c⟩; cases d <;> cases r <;> cases c <;> simp [stepSite,east,south]
  right_inv := by rintro ⟨t,r,c⟩; cases d <;> cases r <;> cases c <;> simp [stepSite,east,south]

def neighborhood (i : Site m) : Finset (Site m) :=
  (univ.image (fun d : Bool => sitePerm m d i)) ∪ (univ.image (fun d : Bool => (sitePerm m d).symm i))
theorem neigh_mem (i j : Site m) : j ∈ neighborhood i ↔ ∃ d : Bool,stepSite d i=j ∨ stepSite d j=i := by
  simp only [neighborhood,mem_union,mem_image,mem_univ,true_and,Equiv.symm_apply_eq]
  change ((∃ d : Bool,stepSite d i=j) ∨ ∃ d : Bool,i=stepSite d j) ↔ _
  grind
theorem neigh_symm (i j : Site m) : j ∈ neighborhood i ↔ i ∈ neighborhood j := by
  simp only [neigh_mem]; grind
theorem neigh_card (i : Site m) : (neighborhood i).card ≤ 4 := by
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans (by decide))
theorem different_color_of_neighbor (i j : Site m) (h : j ∈ neighborhood i) : color i ≠ color j := by
  obtain ⟨d,h|h⟩ := (neigh_mem i j).1 h
  · rw [← h,step_color]; simp
  · rw [← h,step_color]; simp

def write (s : SpinState m) (i : Site m) (v : Bool) := writeSpin s i.1 i.2 v
theorem read_write (s : SpinState m) (i q : Site m) (v : Bool) :
    (write s i v) q.1 q.2 = if q=i then v else s q.1 q.2 := by
  rcases i with ⟨i,c⟩; rcases q with ⟨j,d⟩
  by_cases h : j=i <;> by_cases k : d=c <;> simp [write,writeSpin,update_apply,h,k]
theorem write_comm (s : SpinState m) (i j : Site m) (v b : Bool) (hne : i ≠ j) :
    write (write s i v) j b = write (write s j b) i v := by
  funext t c
  change write (write s i v) j b (t,c).1 (t,c).2 = write (write s j b) i v (t,c).1 (t,c).2
  rw [read_write (write s i v) j (t,c),read_write (write s j b) i (t,c),
    read_write s i (t,c),read_write s j (t,c)]
  split_ifs <;> grind

def siteProb (p : SpinState m → ℝ) (s : SpinState m) (i : Site m) (v : Bool) :=
  p (write s i v)/(∑ b : Bool,p (write s i b))
theorem site_apply (p f : SpinState m → ℝ) (i : Site m) (s : SpinState m) :
    refreshMap p (siteKey i) f s = ∑ b : Bool,siteProb p s i b * f (write s i b) := by
  rcases i with ⟨t,c⟩
  change refresh p (siteKey (t,c)) f s = _
  unfold refresh meanAt weightedSum mass
  rw [site_sum,site_sum]
  simp only [siteProb,write,div_mul_eq_mul_div,← sum_div]

private theorem bond_mixed_zero (J : Couplings m) (K : ℝ) (q i j : Site m) (d : Bool)
    (hne : i≠j) (hno : j ∉ neighborhood i) (s : SpinState m) (a b e : Bool) :
    let F := bondTerm J K d q
    F (write (write s j e) i a)-F (write s i a) -
      (F (write (write s j e) i b)-F (write s i b))=0 := by
  have hx : ¬(q=i ∧ stepSite d q=j) := fun ⟨h,k⟩ => hno ((neigh_mem i j).2 ⟨d,Or.inl (h ▸ k)⟩)
  have hy : ¬(q=j ∧ stepSite d q=i) := fun ⟨h,k⟩ => hno ((neigh_mem i j).2 ⟨d,Or.inr (h ▸ k)⟩)
  simp only [bondTerm,observable,read_write]
  split_ifs <;> simp_all

theorem siteProb_nonadjacent (J : Couplings m) (K : ℝ) (i j : Site m) (hne : i≠j)
    (hno : j ∉ neighborhood i) (s : SpinState m) (b e : Bool) :
    siteProb (gibbs J K) (write s j e) i b = siteProb (gibbs J K) s i b := by
  let V := potential J K
  have mixed (a b : Bool) : V (write (write s j e) i a)-V (write s i a) -
      (V (write (write s j e) i b)-V (write s i b))=0 := by
    simp only [V,potential_bonds,← sum_sub_distrib]
    apply sum_eq_zero; intro q _
    apply sum_eq_zero; intro d _
    exact bond_mixed_zero J K q i j d hne hno s a b e
  let A := fun v => V (write s i v)
  let δ := V (write (write s j e) i false)-V (write s i false)
  have eqA : (fun v => V (write (write s j e) i v)) = fun v => A v + δ := by
    funext v; dsimp [A,δ]; linarith only [mixed v false]
  have prob (x : SpinState m) : siteProb (gibbs J K) x i b=boltzmann (fun v => V (write x i v)) b := by
    simp only [siteProb,gibbs,← sum_div,div_div_div_cancel_right₀ (partition_pos V).ne']
    apply div_div_div_cancel_right₀
    exact (partition_pos V).ne'
  rw [prob,prob,eqA,boltzmann_add_const]

theorem site_maps_commute (J : Couplings m) (K : ℝ) (i j : Site m) (hne : i≠j)
    (hno : j ∉ neighborhood i) (f : SpinState m → ℝ) :
    refreshMap (gibbs J K) (siteKey i) (refreshMap (gibbs J K) (siteKey j) f) =
    refreshMap (gibbs J K) (siteKey j) (refreshMap (gibbs J K) (siteKey i) f) := by
  have hno' : i ∉ neighborhood j := fun h => hno ((neigh_symm i j).2 h)
  funext x
  simp only [site_apply,siteProb_nonadjacent J K i j hne hno,siteProb_nonadjacent J K j i hne.symm hno',mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [write_comm _ i j _ _ hne]; ring

end PlaquetteGap.Ising
