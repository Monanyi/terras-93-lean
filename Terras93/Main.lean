import Terras93.SetupBounds
import Terras93.LowCase
import Terras93.RestartBudget
import Terras93.Rhin

namespace Terras93

theorem initiallyBelow {n k H : Nat} (data : FailureData n k)
    (many : 0 < (data.starts.filter (belowHeight H)).length) :
    n+1 < 2^H := by
  cases listEq : data.starts.filter (belowHeight H) with
  | nil => simp [listEq] at many
  | cons x xs =>
    have inFilter : x ∈ data.starts.filter (belowHeight H) := by simp [listEq]
    obtain ⟨hx, pred⟩ := List.mem_filter.mp inFilter
    have hsmall : x+1 < 2^H := of_decide_eq_true pred
    have hLower := (data.startBounds x hx).1
    omega

/-- If the stated published finite verifications and Rhin inequality are supplied,
every first crossing with at most 93 odd runs descends.
The theorem uses the named compiled finite certificate `weightedTableEval`. -/
theorem terras93 (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target93 := by
  intro n k hn cross countRuns
  by_contra! fail
  obtain ⟨data⟩ := getFailureData hn cross fail
  have bigger := seedAfterRecord seedRange record data hn cross fail countRuns
  have lowerN : 2000 ≤ n := by unfold recordSeed at bigger; omega
  have lower : ∀ x ∈ data.starts, 2000 ≤ x :=
    fun x hx => lowerN.trans (data.startBounds x hx).1
  have last := lowerN.trans fail
  have count : data.starts.length ≤ 93 := by rw [← data.count]; exact countRuns
  have npos : 0 < n := by omega
  have realCount : (runCount n k:ℝ) ≤ 93 := by exact_mod_cast countRuns
  have product := runProductBound data npos fail
  have product93 : (n:ℝ)*logGap k (oddCount n k) ≤ 93 := product.le.trans realCount
  have gapPos : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  have Hnon : 0 ≤ height n := by
    unfold height
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) logTwoHalf)
  have budget := segmentBudget data.blocks logTwoHalf logThreeRatio lower last
  have geo := geoMono (317/200:ℝ) (by norm_num) count
  have height93 : (oddCount n k:ℝ) ≤ height n * geoReal (317/200) 93 :=
    budget.trans (mul_le_mul_of_nonneg_left geo Hnon)
  have cap1 := crossingCutoff93 rhin n k (by omega) cross product93 height93
  have row1 := logGapRow1 k (oddCount n k) cap1 gapPos
  change (209:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row1
  have cap2 : oddCount n k < 205200000000000000000 := by
    by_cases small : n+1 < 2^76
    · exact lowHeightCap data.blocks lower last small count
    · have crowd : 4 ≤ (data.starts.filter (belowHeight 84)).length := by
        by_contra! few
        have cut : ∀ x ∈ data.starts, 2^76 - 1 ≤ x := by
          intro x hx
          have bn := (data.startBounds x hx).1
          omega
        have bd := scaledShortStarts (H := 84) (F := 2^76-1) (r := 3)
          data npos fail count (by decide) (by decide) cut (by omega)
        have num : (3:ℝ)*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) +
            93*((recordSeed:ℝ)/((2^84-1:Nat):ℝ)) < 106/1000 := by norm_num [recordSeed]
        linarith only [row1, bd, num]
      have first := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 84)).length)
      exact restartCap84_3 data.blocks lower last first crowd count
  have row2 := logGapRow2 k (oddCount n k) cap2 gapPos
  change (8020:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row2
  have recordLower : ∀ x ∈ data.starts, recordSeed ≤ x := by
    intro x hx
    exact bigger.le.trans (data.startBounds x hx).1
  have recordPos : 0 < recordSeed := by decide +kernel
  have crowd2 : 6 ≤ (data.starts.filter (belowHeight 76)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 76) (F := recordSeed) (r := 5)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (5:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        93*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) < 802/100 := by norm_num [recordSeed]
    linarith only [row2, bd, num]
  have first76 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 76)).length)
  have cap3 := restartCap76_5 data.blocks lower last first76 crowd2 count
  have row3 := logGapRow3 k (oddCount n k) cap3 gapPos
  change (23800:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row3
  have crowd3 : 15 ≤ (data.starts.filter (belowHeight 76)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 76) (F := recordSeed) (r := 14)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (14:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        93*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) < 238/10 := by norm_num [recordSeed]
    linarith only [row3, bd, num]
  have cap4 := restartCap76_14 data.blocks lower last first76 crowd3 count
  have row4 := logGapRow4 k (oddCount n k) cap4 gapPos
  change (357000:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row4
  have scaledSmall : (recordSeed:ℝ)*logGap k (oddCount n k) < 93 := by
    have ord : (recordSeed:ℝ) ≤ n := by exact_mod_cast bigger.le
    have weak := mul_le_mul_of_nonneg_right ord gapPos.le
    exact (lt_of_le_of_lt weak product).trans_le realCount
  linarith only [row4, scaledSmall]

end Terras93
