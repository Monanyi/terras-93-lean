import Terras93.RunBudgets
import Terras93.RestartSplit
import Terras93.LogRatio

namespace Terras93

/-- Cut at qualifying positions, sum the odd-step estimates of the
    resulting segments and then use geometric convexity. -/
theorem restartBudget {n final k d H r : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^H)
    (many : r+1 ≤ (starts.filter fun x => decide (x+1 < 2^H)).length) :
    (d : ℝ) ≤ H * (geoReal (317/200) (starts.length-r) + r) := by
  obtain ⟨ss,hlen,hcounts,hodds,_,hselect,_,_,hstarts,hends⟩ :=
    path.restart (fun x => decide (x+1 < 2^H)) (decide_eq_true first) many
  have each : ∀ s ∈ ss,
      (s.odds : ℝ) ≤ (H:ℝ)*geoReal (317/200) s.runLen := by
    intro s hs
    have localStart : ∀ x ∈ s.starts, 2000 ≤ x :=
      fun x hx => lower x (hstarts s hs x hx)
    have localEnd : 2000 ≤ s.finish := by
      rcases hends s hs with he | hm
      · rw [he]; exact last
      · exact lower _ hm
    have init : s.start+1 < 2^H := of_decide_eq_true (hselect s hs)
    have bound := segmentBudget s.blocks logTwoHalf logThreeRatio localStart localEnd
    exact le_trans bound (mul_le_mul_of_nonneg_right (heightSmall init).le
      (geoNonneg (317/200:ℝ) (by norm_num) s.runLen))
  have ne : ss.map Segment.runLen ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_map,hlen]; omega
  have g := geoRestart (317/200:ℝ) (by norm_num) ne (Segment.runLens_pos ss)
  rw [hcounts,List.length_map,hlen, Nat.add_sub_add_right, Nat.add_sub_cancel] at g
  calc
    (d:ℝ) = (ss.map (fun s => (s.odds : ℝ))).sum := by
      rw [← hodds, Nat.cast_list_sum, List.map_map]; rfl
    _ ≤ (ss.map (fun s => (H:ℝ)*geoReal (317/200) s.runLen)).sum :=
      List.sum_le_sum each
    _ = (H:ℝ)*((ss.map Segment.runLen).map (geoReal (317/200))).sum := by
      rw [List.sum_map_mul_left, List.map_map]; rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by positivity)

private theorem restartCap {n final k d H r cap : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^H)
    (many : r+1 ≤ (starts.filter fun x => decide (x+1 < 2^H)).length)
    (count : starts.length ≤ 93)
    (numeric : (H:ℝ)*(geoReal (317/200) (93-r) + r) < (cap:ℝ)) : d < cap := by
  have h := restartBudget path lower last first many
  have g := geoMono (317/200:ℝ) (by norm_num) (Nat.sub_le_sub_right count r)
  have hr : (d:ℝ) < (cap:ℝ) := lt_of_le_of_lt
    (le_trans h (mul_le_mul_of_nonneg_left
      (add_le_add_left g (r:ℝ)) (by positivity))) numeric
  exact_mod_cast hr

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem restartCap84_3 {n final k d : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^84)
    (many : 4 ≤ (starts.filter fun x => decide (x+1 < 2^84)).length)
    (count : starts.length ≤ 93) : d < 205200000000000000000 := by
  apply restartCap (H := 84) (r := 3) path lower last first many count
  norm_num [geoReal]

theorem restartCap76_5 {n final k d : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^76)
    (many : 6 ≤ (starts.filter fun x => decide (x+1 < 2^76)).length)
    (count : starts.length ≤ 93) : d < 52100000000000000000 := by
  apply restartCap (H := 76) (r := 5) path lower last first many count
  norm_num [geoReal]

theorem restartCap76_14 {n final k d : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^76)
    (many : 15 ≤ (starts.filter fun x => decide (x+1 < 2^76)).length)
    (count : starts.length ≤ 93) : d < 825000000000000000 := by
  apply restartCap (H := 76) (r := 14) path lower last first many count
  norm_num [geoReal]

end Terras93
