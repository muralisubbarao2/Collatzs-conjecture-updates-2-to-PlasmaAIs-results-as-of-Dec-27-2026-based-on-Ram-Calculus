import Collatz.RamTwoBlock.Statement

namespace Collatz.RamTwoBlock

theorem translate (a c : Int) : digit a c ↔ legal (a+1) (c+1) := by
  unfold digit legal
  omega

theorem digits (a c b : Int) (h : 8*c = 9*a+b) (hb : b=0 ∨ b=1) :
    (a+1)%8 = 1-b := by omega

theorem three (a c : Int) : block (2*a-5) (2*c-5) ↔ digit a c := by
  unfold block digit step
  split <;> split <;> split <;> omega

theorem from_odd (x y : Int) (e : block x y) :
    digit ((x+5)/2) ((y+5)/2) := by
  have h := e.1
  have k := e.2.1
  apply (three _ _).mp
  rw [show 2*((x+5)/2)-5 = x by omega, show 2*((y+5)/2)-5 = y by omega]
  exact e

theorem grow {m n : Int} (lo : 2 ≤ m) (e : legal m n) : m < n := by
  unfold legal at e
  omega

theorem long {m : Nat → Int} (e : admissible m) (i : Nat) : 2 + (i:Int) ≤ m i := by
  induction i with
  | zero => simpa using e.1
  | succ j ih =>
    have h := grow (by omega : 2 ≤ m j) (e.2 j)
    omega

theorem claim : statement := by
  constructor
  · constructor
    · rintro ⟨x,h,f⟩
      refine ⟨fun i => (x i+5)/2, ?_, fun i => from_odd _ _ (f i)⟩
      change 3 ≤ (x 0+5)/2
      omega
    · rintro ⟨h,p,f⟩
      refine ⟨fun i => 2*h i-5, ?_, fun i => (three _ _).mpr (f i)⟩
      change 0 < 2*h 0-5
      omega
  · constructor
    · rintro ⟨h,p,f⟩
      refine ⟨fun i => h i+1, ?_, fun i => (translate _ _).mp (f i)⟩
      change 2 ≤ h 0+1
      omega
    · rintro ⟨m,p,f⟩
      refine ⟨fun i => m i-1, ?_, ?_⟩
      · change 3 ≤ m 0-1
        have h := (f 0).1
        omega
      intro i
      apply (translate _ _).mpr
      simpa using f i

end Collatz.RamTwoBlock
