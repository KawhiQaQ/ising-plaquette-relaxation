import PlaquetteGap.HeatBath

noncomputable section
open Finset
namespace PlaquetteGap.Ising
abbrev Tile (m : ℕ) := ZMod m × ZMod m
abbrev Corner := Bool × Bool
abbrev Site (m : ℕ) := Tile m × Corner
abbrev SpinState (m : ℕ) := Tile m → Corner → Bool

def spin (b : Bool) : ℝ := if b then 1 else -1
/-- Four internal bonds per tile: two horizontal, then two vertical. -/
structure Couplings (m : ℕ) where
  horizontal : Tile m → Bool → Bool
  vertical : Tile m → Bool → Bool
  right : Tile m → Bool → ℝ
  down : Tile m → Bool → ℝ

def localInteraction {m} (J : Couplings m) (t : Tile m) (a : Corner → Bool) : ℝ :=
  ∑ b : Bool, (spin (J.horizontal t b) * spin (a (b,false)) * spin (a (b,true)) +
    spin (J.vertical t b) * spin (a (false,b)) * spin (a (true,b)))
def east {m} (t : Tile m) : Tile m := (t.1,t.2+1)
def south {m} (t : Tile m) : Tile m := (t.1+1,t.2)
def stepTile {m} (dir : Bool) (t : Tile m) := if dir then south t else east t
def interfaceEnergy {m} (J : Couplings m) (dir : Bool) (t : Tile m) (a b : Corner → Bool) : ℝ :=
  if dir then ∑ h : Bool, J.down t h * spin (a (true,h)) * spin (b (false,h))
  else ∑ h : Bool, J.right t h * spin (a (h,true)) * spin (b (h,false))
def externalInteraction {m} (J : Couplings m) (t : Tile m) (s : SpinState m) : ℝ :=
  ∑ d : Bool, interfaceEnergy J d t (s t) (s (stepTile d t))
def potential {m} [NeZero m] (J : Couplings m) (K : ℝ) (s : SpinState m) : ℝ :=
  ∑ t, (K * localInteraction J t (s t) + externalInteraction J t s)
def gibbs {m} [NeZero m] (J : Couplings m) (K : ℝ) (s : SpinState m) : ℝ :=
  Real.exp (potential J K s) / ∑ u, Real.exp (potential J K u)
theorem gibbs_pos {m} [NeZero m] (J : Couplings m) (K : ℝ) (s : SpinState m) :
    0 < gibbs J K s := by
  unfold gibbs
  exact div_pos (Real.exp_pos _) (Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)
theorem gibbs_sum {m} [NeZero m] (J : Couplings m) (K : ℝ) : ∑ s, gibbs J K s = 1 := by
  unfold gibbs
  rw [← sum_div, div_self]
  exact ne_of_gt (Finset.sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)

def mask {m} (sites : Site m → Bool) (s : SpinState m) : SpinState m :=
  fun t a => if sites (t,a) then false else s t a
def color {m} (i : Site m) : Bool := xor i.2.1 i.2.2
def colorRefresh {m} [NeZero m] (J : Couplings m) (K : ℝ) (b : Bool) :=
  refresh (gibbs J K) (mask (fun i => decide (color i = b)))
def sweep {m} [NeZero m] (J : Couplings m) (K : ℝ) (f : SpinState m → ℝ) :=
  colorRefresh J K false (colorRefresh J K true f)
def siteKey {m} (i : Site m) := mask (fun j => decide (j=i))
def tileKey {m} (t : Tile m) := mask (fun j => decide (j.1=t))
def siteForm {m} [NeZero m] (J : Couplings m) (K : ℝ) (f : SpinState m → ℝ) :=
  ∑ i : Site m, energy (gibbs J K) (siteKey i) f
def unfrustrated {m} (J : Couplings m) (t : Tile m) : Bool :=
  decide ((spin (J.horizontal t false) * spin (J.horizontal t true) *
    spin (J.vertical t false) * spin (J.vertical t true)) = 1)
def fraction {m} [NeZero m] (J : Couplings m) : ℝ :=
  ((Finset.univ.filter (fun t => unfrustrated J t)).card : ℝ) / Fintype.card (Tile m)
def spinIAT {m} [NeZero m] (J : Couplings m) (K : ℝ) (i : Site m) : ℝ :=
  let f : SpinState m → ℝ := fun s => spin (s i.1 i.2)
  1 + 2 * ∑' n : ℕ, ∑ s, gibbs J K s * f s * ((sweep J K)^[n+1] f) s
def averageIAT {m} [NeZero m] (J : Couplings m) (K : ℝ) : ℝ :=
  (∑ i, spinIAT J K i) / Fintype.card (Site m)

end PlaquetteGap.Ising
