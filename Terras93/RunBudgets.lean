import Terras93.Height

namespace Terras93

theorem geoGeLength (A : ℝ) (ha : 1 ≤ A) (t : Nat) :
    (t:ℝ) ≤ geoReal A t := by
  induction t with
  | zero => simp [geoReal]
  | succ t ih =>
    simp only [geoReal, Nat.cast_succ]
    have nonneg := geoNonneg A (by linarith) t
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) nonneg]

theorem shiftedHeightStep {a b x z y : Nat}
    (realTwo : (1/2:ℝ) ≤ Real.log 2)
    (ratio : Real.log 3 ≤ (317/200:ℝ)*Real.log 2)
    (ylower : 2000 ≤ y) (hb : 1 ≤ b)
    (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y) :
    height y - 17/10 ≤ (317/200:ℝ)*(height x-17/10) := by
  have h := heightEvenOddBundle realTwo ratio ylower oddRun evenRun
  have l := oddRunHeight oddRun
  have bR : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith

theorem weightedSegmentBudget {x y k d : Nat} {starts : List Nat}
    (path : BlocksCore x y k d starts)
    (realTwo : (1/2:ℝ) ≤ Real.log 2)
    (ratio : Real.log 3 ≤ (317/200:ℝ)*Real.log 2)
    (startLower : ∀ a ∈ starts, 2000 ≤ a) (finalLower : 2000 ≤ y) :
    (d:ℝ) ≤ (height x-17/10)*geoReal (317/200) starts.length + (17/10:ℝ)*starts.length := by
  induction path with
  | nil => simp [geoReal]
  | @cons x z y final a b k d rest hx hy ha hb ho he tail ih =>
    have hYL : 2000 ≤ y := by
      cases tail with
      | nil => exact finalLower
      | cons => exact startLower _ (by simp)
    have hl : ∀ v ∈ rest, 2000 ≤ v := fun v m => startLower _ (by simp [m])
    have hind := ih hl finalLower
    have hfirst := oddRunHeight ho
    have hshift := shiftedHeightStep realTwo ratio hYL hb ho he
    have nonneg := geoNonneg (317/200:ℝ) (by norm_num) rest.length
    have prod := mul_le_mul_of_nonneg_right hshift nonneg
    simp only [List.length_cons, geoReal, Nat.cast_add, Nat.cast_succ]
    nlinarith only [hind,hfirst,prod]

theorem segmentBudget {x y k d : Nat} {starts : List Nat}
    (path : BlocksCore x y k d starts)
    (realTwo : (1/2:ℝ) ≤ Real.log 2)
    (ratio : Real.log 3 ≤ (317/200:ℝ)*Real.log 2)
    (startLower : ∀ a ∈ starts, 2000 ≤ a) (finalLower : 2000 ≤ y) :
    (d:ℝ) ≤ height x*geoReal (317/200) starts.length := by
  have h := weightedSegmentBudget path realTwo ratio startLower finalLower
  have q := geoGeLength (317/200:ℝ) (by norm_num) starts.length
  linarith

end Terras93
