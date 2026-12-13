import Terras93.LogBudget
import Terras93.Restart

namespace Terras93

noncomputable def height (x : Nat) : ℝ :=
  Real.log ((x:ℝ)+1) / Real.log 2

private theorem logTwoPositive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem heightSmall {x H : Nat} (small : x+1 < 2^H) : height x < H := by
  have hlt : (x:ℝ)+1 < (2:ℝ)^H := by exact_mod_cast small
  have hv := Real.strictMonoOn_log (show (x:ℝ)+1 ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity)
    (show (2:ℝ)^H ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity) hlt
  rw [Real.log_pow] at hv
  exact (div_lt_iff₀ logTwoPositive).mpr hv

theorem oddRunHeight {a x z : Nat} (oddRun : AuditLocal.run 1 a x z) :
    (a:ℝ) ≤ height x := by
  obtain ⟨u,hu,eq,_⟩ := AuditLocal.odd_factor oddRun
  have bound : 2^a ≤ x+1 := by rw [eq]; exact Nat.le_mul_of_pos_right _ hu
  have hv : (2:ℝ)^a ≤ (x:ℝ)+1 := by exact_mod_cast bound
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show (2:ℝ)^a ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity)
    (show (x:ℝ)+1 ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity) hv
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ logTwoPositive).mpr hlog

theorem heightEvenOddBundle {a b x z y : Nat}
    (realTwo : (1/2:ℝ) ≤ Real.log 2)
    (ratio : Real.log 3 ≤ (317/200:ℝ)*Real.log 2)
    (ylower : 2000 ≤ y)
    (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y) :
    height y ≤ height x + (117/200:ℝ)*(a:ℝ) - b + 1/1000 := by
  have yp : (0:ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hOdd : (3:ℝ)^a*((x:ℝ)+1)=(2:ℝ)^a*((z:ℝ)+1) := by
    exact_mod_cast AuditLocal.odd_scale oddRun
  have hEven : (z:ℝ)=(2:ℝ)^b*(y:ℝ) := by
    exact_mod_cast AuditLocal.even_scale evenRun
  have zp : (0:ℝ) < z := by rw [hEven]; positivity
  have hLO := congrArg Real.log hOdd
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hLO
  have hLE := congrArg Real.log hEven
  rw [Real.log_mul (by positivity) yp.ne', Real.log_pow] at hLE
  have hMono : Real.log (z:ℝ) ≤ Real.log ((z:ℝ)+1) :=
    Real.strictMonoOn_log.monotoneOn
      (show (z:ℝ) ∈ Set.Ioi 0 from zp)
      (show (z:ℝ)+1 ∈ Set.Ioi 0 by simp only [Set.mem_Ioi]; positivity) (by linarith)
  have hl := Real.log_le_sub_one_of_pos (show 0<((y:ℝ)+1)/(y:ℝ) by positivity)
  rw [Real.log_div (by positivity) yp.ne'] at hl
  have hRatio : ((y:ℝ)+1)/(y:ℝ)-1 = 1/(y:ℝ) := by field_simp; ring
  rw [hRatio] at hl
  have htiny : 1/(y:ℝ) ≤ 1/2000 := by
    have hh : (2000:ℝ) ≤ y := by exact_mod_cast ylower
    exact one_div_le_one_div_of_le (by norm_num) hh
  have haf := mul_le_mul_of_nonneg_left ratio (show (0:ℝ) ≤ a by positivity)
  unfold height
  apply (div_le_iff₀ logTwoPositive).mpr
  have cancel := div_mul_cancel₀ (Real.log ((x:ℝ)+1)) logTwoPositive.ne'
  rw [add_mul, sub_mul, add_mul, cancel]
  nlinarith only [hLO, hLE, hMono, hl, htiny, haf, realTwo]

end Terras93
