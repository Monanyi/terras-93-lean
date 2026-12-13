import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Terras93
open Finset

/-- Fixed-point floor sum in the two logarithm certificates. -/
def logFloorSum (S q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => logFloorSum S q i + (2*S) / ((2*i+1)*q^(2*i+1))

private theorem castDivFence (a b : ℕ) (hb : 0 < b) :
    (↑(a/b) : ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b) : ℝ)+1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').2
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').2
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem floorTermFence (S q i : ℕ) (hq : 0 < q) :
    let t := (2*S)/((2*i+1)*q^(2*i+1))
    let a : ℝ := 2*S*((1/(q:ℝ))^(2*i+1)/(2*(i:ℝ)+1))
    (t:ℝ) ≤ a ∧ a ≤ (t:ℝ)+1 := by
  dsimp only
  have h := castDivFence (2*S) ((2*i+1)*q^(2*i+1)) (by positivity)
  have hi : (↑(2*S:ℕ) : ℝ) / ↑((2*i+1)*q^(2*i+1) : ℕ) =
      2*S*((1/(q:ℝ))^(2*i+1)/(2*(i:ℝ)+1)) := by
    push_cast
    rw [one_div, inv_pow]
    field_simp
  rw [hi] at h
  exact h

private theorem floorSumFence (S q n : ℕ) (hq : 0 < q) :
    let a : ℝ := 2*S*(∑ i ∈ range n, (1/(q:ℝ))^(2*i+1)/(2*(i:ℝ)+1))
    (logFloorSum S q n : ℝ) ≤ a ∧ a ≤ (logFloorSum S q n : ℝ) + n := by
  dsimp only
  induction n with
  | zero => simp [logFloorSum]
  | succ i ih =>
    rw [sum_range_succ, mul_add, logFloorSum, Nat.cast_add, Nat.cast_succ]
    have ht := floorTermFence S q i hq
    dsimp only at ht
    constructor <;> linarith only [ht.1, ht.2, ih.1, ih.2]

private theorem logTailLtOne (S q n : ℕ) (hq : 1 < q)
    (h : 2*S*q*q < q^(2*n+1)*(q*q-1)) :
    2*(S:ℝ)*((1/(q:ℝ))^(2*n+1)/(1-(1/(q:ℝ))^2)) < 1 := by
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have hqq : 1 ≤ q*q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn := Nat.cast_lt (α := ℝ) |>.mpr h
  push_cast [Nat.cast_sub hqq] at hn
  have hx : 0 < 1 - (1/(q:ℝ))^2 := by
    have : (1:ℝ)/q < 1 := (div_lt_one hp).2 hq'
    nlinarith [show (0:ℝ) < 1/q by positivity]
  rw [← mul_div_assoc, div_lt_iff₀ hx, one_mul]
  rw [one_div, inv_pow, inv_pow]
  field_simp
  linarith only [hn]

/-- Analytic interpretation of the floor sum. At x = 1/q this uses
Mathlib's upper and lower estimates for log ((1+x)/(1-x)). -/
theorem logFloorSum_bounds (S q n : ℕ) (hq : 1 < q)
    (htail : 2*S*q*q < q^(2*n+1)*(q*q-1)) :
    let L := (S:ℝ)*Real.log ((1+1/(q:ℝ))/(1-1/(q:ℝ)))
    (logFloorSum S q n : ℝ) ≤ L ∧ L < (↑(logFloorSum S q n+n+1) : ℝ) := by
  dsimp only
  have hq' : (1:ℝ) < q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  have h0 : (0:ℝ) ≤ 1/q := by positivity
  have h1 : (1:ℝ)/q < 1 := (div_lt_one hp).2 hq'
  have hS : (0:ℝ) ≤ 2*S := by positivity
  have hfloor := floorSumFence S q n (by omega)
  dsimp only at hfloor
  have hl := mul_le_mul_of_nonneg_left (Real.sum_range_le_log_div h0 h1 n) hS
  have hu := mul_le_mul_of_nonneg_left (Real.log_div_le_sum_range_add h0 h1 n) hS
  have ht := logTailLtOne S q n hq htail
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
  constructor
  · linarith only [hl, hfloor.1]
  · linarith only [hu, hfloor.2, ht]

def logScale : ℕ := 10^90
def logTwoLo : ℕ := 693147180559945309417232121458176568075500134360255254120680009493393621969694715605863272
def logTwoHi : ℕ := logTwoLo + 190 + 1
def logThreeHalvesLo : ℕ := 405465108108164381978013115464349136571990423462494197614014324144100671248914251267752394
def logThreeHalvesHi : ℕ := logThreeHalvesLo + 190 + 1
def logThreeLo : ℕ := logTwoLo + logThreeHalvesLo
def logThreeHi : ℕ := logTwoHi + logThreeHalvesHi

set_option maxRecDepth 10000 in
theorem logFloorThree : logFloorSum logScale 3 190 = logTwoLo := by decide +kernel

set_option maxRecDepth 10000 in
theorem logFloorFive : logFloorSum logScale 5 190 = logThreeHalvesLo := by decide +kernel

theorem logTwoFence :
    (logTwoLo:ℝ) ≤ (logScale:ℝ)*Real.log 2 ∧
    (logScale:ℝ)*Real.log 2 < (logTwoHi:ℝ) := by
  have h := logFloorSum_bounds logScale 3 190 (by decide) (by decide +kernel)
  dsimp only at h
  rw [logFloorThree, show ((1 + 1 / (↑(3:ℕ) : ℝ)) / (1 - 1 / (↑(3:ℕ) : ℝ))) = 2 by norm_num] at h
  exact h

theorem logThreeHalvesFence :
    (logThreeHalvesLo:ℝ) ≤ (logScale:ℝ)*Real.log (3/2) ∧
    (logScale:ℝ)*Real.log (3/2) < (logThreeHalvesHi:ℝ) := by
  have h := logFloorSum_bounds logScale 5 190 (by decide) (by decide +kernel)
  dsimp only at h
  rw [logFloorFive, show ((1 + 1 / (↑(5:ℕ) : ℝ)) / (1 - 1 / (↑(5:ℕ) : ℝ))) = 3/2 by norm_num] at h
  exact h

theorem logThreeFence :
    (logThreeLo:ℝ) ≤ (logScale:ℝ)*Real.log 3 ∧
    (logScale:ℝ)*Real.log 3 < (logThreeHi:ℝ) := by
  have hlo := add_le_add logTwoFence.1 logThreeHalvesFence.1
  have hhi := add_lt_add logTwoFence.2 logThreeHalvesFence.2
  have heq : Real.log 3 = Real.log 2 + Real.log (3/2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [heq, mul_add, logThreeLo, logThreeHi, Nat.cast_add, Nat.cast_add]
  exact ⟨hlo, hhi⟩

end Terras93
