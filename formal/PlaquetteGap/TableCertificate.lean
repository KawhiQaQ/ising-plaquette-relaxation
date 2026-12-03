import PlaquetteGap.HalfTable
open Finset
namespace PlaquetteGap.Ising
open Square
def bitSign (d : Bool) (s : Side) := signed (if d then s.2 else s.1)
def productSign (s : Side) := signed s.1*signed s.2
def phase (j : Word) (b : Bool) := signed (view j (false,false))*signed (view j (true,!b))
def hLin (j : Word) (b : Bool) (u v : Side) :=
  2*(fieldI (firstSign j b u)*signed v.1 + fieldI (secondSign j b u)*signed v.2)
def hQuad (j : Word) (b : Bool) (u v : Side) :=
  fieldI (firstSign j b u)*signed v.1*fieldI (secondSign j b u)*signed v.2
def component (j : Word) (b : Bool) (u v : Side) (n : Fin 5) : ℤ :=
  ∑ k : Side,
    let x := hLin j (!b) u k
    let y := hLin j b k v
    let X := hQuad j (!b) u k
    let Y := hQuad j b k v
    match n with
    | 0 => 16
    | 1 => 4*(x+y)
    | 2 => 4*(X+Y)+x*y
    | 3 => x*Y+y*X
    | 4 => X*Y

private def tableOK (j : Word) : Prop :=
  (∀ b u v, component j b u v 0=64 ∧ component j b u v 1=0 ∧ component j b u v 3=0) ∧
  (∀ b u d,
    (∑ v : Side, component j b u v 2*bitSign d v)=128*(bitSign d u+
        if even j then phase j b*bitSign (!d) u else 0) ∧
    (∑ v : Side, component j b u v 4*bitSign d v)=0) ∧
  (∀ b u, (∑ v : Side,component j b u v 2*productSign v)=(if even j then 128*phase j b else 0) ∧
    (∑ v : Side,component j b u v 4*productSign v)=(if even j then 64*(phase j b+productSign u) else 0)) ∧
  (∀ b u v t, (∑ y : Side, max 0 (component j b u y 2-component j b v y 2 +
      if t = true then component j b u y 4-component j b v y 4 else 0)) ≤ (if even j then 256 else 128))

private instance (j : Word) : Decidable (tableOK j) := by unfold tableOK; infer_instance
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table0 : tableOK 0 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table1 : tableOK 1 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table2 : tableOK 2 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table3 : tableOK 3 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table4 : tableOK 4 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table5 : tableOK 5 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table6 : tableOK 6 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table7 : tableOK 7 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table8 : tableOK 8 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table9 : tableOK 9 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table10 : tableOK 10 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table11 : tableOK 11 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table12 : tableOK 12 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table13 : tableOK 13 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table14 : tableOK 14 := by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
private theorem table15 : tableOK 15 := by decide
theorem validTable (j : Word) : tableOK j := by
  fin_cases j
  · exact table0
  · exact table1
  · exact table2
  · exact table3
  · exact table4
  · exact table5
  · exact table6
  · exact table7
  · exact table8
  · exact table9
  · exact table10
  · exact table11
  · exact table12
  · exact table13
  · exact table14
  · exact table15
end PlaquetteGap.Ising
