import PlaquetteGap.Interactions
import PlaquetteGap.Variance

/-! A finite path certificate for the isolated four-spin square.
  The table entries witness paths. Lean checks each single-site edge and each
  energy barrier by kernel reduction for every sign pattern and starting state. -/
open Finset Function
namespace PlaquetteGap.Ising.Square
abbrev Word := Fin 16
def view (u : Word) (d : Corner) : Bool :=
  u.val.testBit (if d.1 then (if d.2 then 3 else 2) else (if d.2 then 1 else 0))
def compose (a b c d : Bool) : Word :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat, by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
def encode (f : Corner → Bool) := compose (f (false,false)) (f (false,true)) (f (true,false)) (f (true,true))
theorem view_compose (a b c d : Bool) : view (compose a b c d) = fun z =>
    if z.1 then (if z.2 then d else c) else (if z.2 then b else a) := by
  funext z
  obtain ⟨x,y⟩ := z
  cases x <;> cases y <;> cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem view_encode (f : Corner → Bool) : view (encode f) = f := by
  unfold encode
  rw [view_compose]
  funext ⟨x,y⟩
  cases x <;> cases y <;> rfl
def signed (b : Bool) : ℤ := if b then 1 else -1
def score (j s : Word) : ℤ :=
  let v := fun a b => signed (view s (a,b))
  let t := fun a b => signed (view j (a,b))
  t false false*v false false*v false true + t false true*v true false*v true true +
  t true false*v false false*v true false + t true true*v false true*v true true
def even (j : Word) := decide (signed (view j (false,false))*signed (view j (false,true))*
    signed (view j (true,false))*signed (view j (true,true))=1)
def barrier (j : Word) : ℤ := if even j then 4 else 0
def edge (x y : Word) := ∃ c : Corner, ∀ d : Corner, d ≠ c → view x d = view y d
instance (x y : Word) : Decidable (edge x y) := inferInstanceAs (Decidable (∃ c : Corner, ∀ d : Corner, d ≠ c → view x d = view y d))
def root : Word → Word := ![6,3,1,3,2,7,2,0,1,4,1,0,5,0,0,0]
private def mid1 : Word → Word → Word := ![![2,0,6,2,6,4,6,6,10,8,14,10,14,12,6,14],![1,3,3,3,6,7,7,3,9,11,11,3,8,15,15,11],![1,1,3,1,5,1,2,5,9,1,11,9,13,9,12,13],![1,3,3,3,5,7,7,3,9,11,11,3,13,15,15,11],![2,0,2,2,6,7,2,6,10,8,2,10,14,9,10,14],![1,3,3,7,5,7,7,7,9,11,11,15,13,15,15,7],![2,0,2,2,6,4,2,6,10,8,2,10,14,12,10,14],![0,0,0,2,0,4,4,3,0,8,8,10,8,12,12,13],![1,1,3,1,5,1,4,5,9,1,11,9,13,9,10,13],![4,0,0,2,4,4,4,6,12,8,8,10,4,12,12,14],![1,1,3,1,5,1,7,5,9,1,11,9,13,9,15,13],![0,0,0,1,0,4,4,6,0,8,8,3,4,12,12,14],![1,5,3,1,5,5,7,5,9,13,11,9,13,5,15,13],![0,0,0,2,0,4,4,5,0,8,8,10,8,12,12,11],![0,0,0,2,0,1,4,6,0,8,2,10,8,5,10,14],![0,0,0,2,0,4,4,6,0,8,8,10,8,12,12,14]]
private def mid2 : Word → Word → Word := ![![6,2,6,6,6,6,6,6,14,10,6,14,6,14,6,6],![3,3,3,3,7,3,3,3,11,3,3,3,9,11,11,3],![1,1,1,1,1,1,3,1,1,1,9,1,9,1,13,9],![3,3,3,3,7,3,3,3,11,3,3,3,15,11,11,3],![2,2,2,2,2,6,2,2,2,10,2,2,10,8,2,10],![3,7,7,7,7,7,7,7,11,15,15,7,15,7,7,7],![2,2,2,2,2,6,2,2,2,10,2,2,10,14,2,10],![0,0,0,0,0,0,0,2,0,0,0,8,0,8,8,12],![1,1,1,1,1,1,5,1,1,1,9,1,9,1,11,9],![4,4,4,0,4,4,4,4,4,12,12,8,4,4,4,12],![1,1,1,1,1,1,5,1,1,1,9,1,9,1,13,9],![0,0,0,0,0,0,0,4,0,0,0,1,0,8,4,12],![5,5,1,5,5,5,5,5,13,5,9,13,5,5,13,5],![0,0,0,0,0,0,0,4,0,0,0,8,0,8,8,10],![0,0,0,0,0,0,0,4,0,0,0,8,0,1,2,10],![0,0,0,0,0,0,0,4,0,0,0,8,0,8,8,12]]
private def mid3 : Word → Word → Word := ![![6,6,6,6,6,6,6,6,6,14,6,6,6,6,6,6],![3,3,3,3,3,3,3,3,3,3,3,3,11,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1],![3,3,3,3,3,3,3,3,3,3,3,3,11,3,3,3],![2,2,2,2,2,2,2,2,2,2,2,2,2,10,2,2],![7,7,7,7,7,7,7,7,15,7,7,7,7,7,7,7],![2,2,2,2,2,2,2,2,2,2,2,2,2,10,2,2],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1],![4,4,4,4,4,4,4,4,4,4,4,12,4,4,4,4],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,9,1],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4],![5,5,5,5,5,5,5,5,5,5,13,5,5,5,5,5],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8]]

structure PathOK (j s a b c : Word) : Prop where
  e₀ : edge s a
  e₁ : edge a b
  e₂ : edge b c
  e₃ : edge c (root j)
  h1 : score j s ≤ score j a + barrier j
  h2 : score j s ≤ score j b + barrier j
  h3 : score j s ≤ score j c + barrier j
  h4 : score j s ≤ score j (root j) + barrier j

private def cert (j s : Word) : Prop :=
  let a := mid1 j s
  let b := mid2 j s
  let c := mid3 j s
  edge s a ∧ edge a b ∧ edge b c ∧ edge c (root j) ∧
  score j s ≤ score j a + barrier j ∧ score j s ≤ score j b + barrier j ∧
  score j s ≤ score j c + barrier j ∧ score j s ≤ score j (root j) + barrier j
private instance (j s : Word) : Decidable (cert j s) := by unfold cert; infer_instance
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert0 : ∀ s : Word, cert 0 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert1 : ∀ s : Word, cert 1 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert2 : ∀ s : Word, cert 2 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert3 : ∀ s : Word, cert 3 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert4 : ∀ s : Word, cert 4 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert5 : ∀ s : Word, cert 5 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert6 : ∀ s : Word, cert 6 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert7 : ∀ s : Word, cert 7 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert8 : ∀ s : Word, cert 8 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert9 : ∀ s : Word, cert 9 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert10 : ∀ s : Word, cert 10 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert11 : ∀ s : Word, cert 11 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert12 : ∀ s : Word, cert 12 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert13 : ∀ s : Word, cert 13 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert14 : ∀ s : Word, cert 14 s := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cert15 : ∀ s : Word, cert 15 s := by decide
theorem path_exists (j s : Word) : ∃ a b c, PathOK j s a b c := by
  have h : cert j s := by
    fin_cases j
    · exact cert0 s
    · exact cert1 s
    · exact cert2 s
    · exact cert3 s
    · exact cert4 s
    · exact cert5 s
    · exact cert6 s
    · exact cert7 s
    · exact cert8 s
    · exact cert9 s
    · exact cert10 s
    · exact cert11 s
    · exact cert12 s
    · exact cert13 s
    · exact cert14 s
    · exact cert15 s
  obtain ⟨e₀,e₁,e₂,e₃,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨_,_,_,⟨e₀,e₁,e₂,e₃,h₁,h₂,h₃,h₄⟩⟩
end PlaquetteGap.Ising.Square
