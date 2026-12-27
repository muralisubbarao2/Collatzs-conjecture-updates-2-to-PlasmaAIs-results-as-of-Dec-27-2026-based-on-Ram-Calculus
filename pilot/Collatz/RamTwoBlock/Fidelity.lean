import Collatz.RamTwoBlock.Statement

namespace Collatz.RamTwoBlock

private theorem pin_110 : block 11 13 ∧ digit 8 9 ∧ legal 9 10 := by
  unfold block step digit legal
  decide +kernel

private theorem pin_101 : block 9 11 ∧ digit 7 8 ∧ legal 8 9 := by
  unfold block step digit legal
  decide +kernel

private theorem pin_small : ¬ legal 2 2 ∧ ¬ legal 3 3 ∧ ¬ legal 7 7 := by
  unfold legal
  decide +kernel

end Collatz.RamTwoBlock
