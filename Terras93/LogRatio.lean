import Terras93.LogFence

namespace Terras93

theorem logTwoHalf : (1/2:ℝ) ≤ Real.log 2 := by
  have hs : 0 < (logScale:ℝ) := by unfold logScale; positivity
  have h := (Nat.cast_le (α := ℝ)).mpr
    (show logScale ≤ 2*logTwoLo by decide +kernel)
  push_cast at h
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h, logTwoFence.1]

theorem logThreeRatio : Real.log 3 ≤ (317/200:ℝ)*Real.log 2 := by
  have hs : 0 < (logScale:ℝ) := by unfold logScale; positivity
  have h := (Nat.cast_lt (α := ℝ)).mpr
    (show 200*logThreeHi < 317*logTwoLo by decide +kernel)
  push_cast at h
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [h, logTwoFence.1, logThreeFence.2]

end Terras93
