import Collatz.RamSignedBox.Statement

/-! Scope checks, not an independent statement-fidelity review. -/
namespace Collatz.RamSignedBox

private theorem pin_even : step (-4) = -2 := by decide +kernel
private theorem pin_odd : step (-5) = -7 := by decide +kernel
private theorem pin_endpoints : Edge 9464 4732 ∧ Edge (-9464) (-4732) := by
  unfold Edge
  decide +kernel
private theorem pin_exit : ¬ Edge 9463 14195 ∧ step 9463 = 14195 := by
  unfold Edge
  decide +kernel
private theorem pin_no_zero (x : Int) : ¬ Closed x 0 := fun h => Nat.lt_irrefl 0 h.1
private theorem pin_laps : table.map Row.len = [1,1,2,3,11] ∧
    vertices.length = 18 ∧ vertices.Nodup := by decide +kernel
private theorem pin_pair : Closed 1 4 ∧ ¬ FirstReturn 1 4 := by
  constructor
  · refine ⟨by decide, by decide +kernel, ?_⟩
    intro i hi
    have h : ∀ j ∈ List.range 4, Edge (atTime 1 j) (atTime 1 (j+1)) := by
      unfold Edge
      decide +kernel
    exact h i (List.mem_range.mpr hi)
  · exact fun h => h.2 2 (by decide) (by decide) (by decide +kernel)

end Collatz.RamSignedBox
