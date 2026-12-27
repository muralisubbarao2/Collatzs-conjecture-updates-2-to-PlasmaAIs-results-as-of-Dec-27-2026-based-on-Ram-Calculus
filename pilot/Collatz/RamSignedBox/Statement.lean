/-!
Signed shortcut dynamics restricted to the induced integer graph on [-9464,9464].
A cycle leaving the interval and returning is NOT a closed walk of this graph.
Review namespace; no corpus claim number assigned.
-/
namespace Collatz.RamSignedBox

def step (x : Int) : Int := if x % 2 = 0 then x / 2 else (3*x+1)/2

def atTime (x : Int) : Nat → Int
  | 0 => x
  | n+1 => step (atTime x n)

def centers : List Int := [0,-1,1,-5,-17]

/-- The induced directed graph. A step leaving the interval is not an edge. -/
def Edge (x y : Int) : Prop :=
  x.natAbs ≤ 9464 ∧ y.natAbs ≤ 9464 ∧ y = step x

/-- Closed walk of exactly P positive steps in the induced graph. -/
def Closed (x : Int) (P : Nat) : Prop :=
  0 < P ∧ atTime x P = x ∧ ∀ i < P, Edge (atTime x i) (atTime x (i+1))

def Cyclic (x : Int) : Prop := ∃ P, Closed x P

structure Row where
  start : Int
  len : Nat
  nodes : List Int
  bits : List Int

def table : List Row := [
  ⟨0,   1, [0], [0]⟩,
  ⟨-1,  1, [-1], [1]⟩,
  ⟨1,   2, [1,2], [1,0]⟩,
  ⟨-5,  3, [-5,-7,-10], [1,1,0]⟩,
  ⟨-17, 11, [-17,-25,-37,-55,-82,-41,-61,-91,-136,-68,-34],
    [1,1,1,1,0,1,1,1,0,0,0]⟩ ]

def vertices := table.flatMap Row.nodes

/-- A primitive closed lap, rather than an arbitrary positive number of laps. -/
def FirstReturn (x : Int) (P : Nat) : Prop :=
  Closed x P ∧ ∀ n, 0 < n → n < P → atTime x n ≠ x


def statement : Prop :=
  ∀ (x : Int) (P : Nat), Closed x P ↔
    0 < P ∧ ∃ a ∈ table, x ∈ a.nodes ∧ a.len ∣ P

end Collatz.RamSignedBox
