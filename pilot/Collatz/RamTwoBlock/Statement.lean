/-! The shifted positive-integer two-block correspondence. -/
namespace Collatz.RamTwoBlock

def step (x : Int) : Int := if x % 2 = 0 then x / 2 else (3*x+1)/2

def block (x y : Int) : Prop :=
  x % 2 = 1 ∧ y % 2 = 1 ∧ step (step (step x)) = y ∧
    ((step x % 2 = 1 ∧ step (step x) % 2 = 0) ∨
     (step x % 2 = 0 ∧ step (step x) % 2 = 1))

def digit (a c : Int) : Prop := 8*c = 9*a ∨ 8*c = 9*a+1

def legal (m n : Int) : Prop := (m%8 = 0 ∨ m%8 = 1) ∧ n = m + m/8

def blocks (x : Nat → Int) : Prop := 0 < x 0 ∧ ∀ i, block (x i) (x (i+1))

def heights (h : Nat → Int) : Prop := 3 ≤ h 0 ∧ ∀ i, digit (h i) (h (i+1))

def admissible (m : Nat → Int) : Prop := 2 ≤ m 0 ∧ ∀ i, legal (m i) (m (i+1))

def originalToHeights : Prop := (∃ x, blocks x) ↔ ∃ h, heights h

def heightsToShifted : Prop := (∃ h, heights h) ↔ ∃ m, admissible m

def statement : Prop := originalToHeights ∧ heightsToShifted

end Collatz.RamTwoBlock
