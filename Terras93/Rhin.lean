import Terras93.Height
import Terras93.LogGap
import Terras93.Restart
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Terras93

theorem geoRealClosed (A : ℝ) (t : ℕ) :
    (A-1)*geoReal A t = A^t-1 := by
  induction t with
  | zero => simp [geoReal]
  | succ t ih =>
    rw [geoReal, pow_succ]
    linarith only [congrArg (fun z : ℝ => A*z) ih]

theorem geo93Bound :
    geoReal (317/200:ℝ) 93 ≤ 6850000000000000000 := by
  have h := geoRealClosed (317/200:ℝ) 93
  have hnum : (317/200:ℝ)^93 - 1 ≤ (317/200-1)*6850000000000000000 := by norm_num
  linarith only [h, hnum]

private theorem rhinHeightBound (n k j : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkcap : k < 2^(j+2))
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 93/(n:ℝ)) :
    Real.log ((n:ℝ)+1) / Real.log 2 < 7+(133/10:ℝ)*((j:ℝ)+2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hp := Real.rpow_pos_of_pos hkp (133/10:ℝ)
  have hone : (1:ℝ) ≤ (k:ℝ)^(133/10:ℝ) :=
    Real.one_le_rpow hk' (by norm_num)
  rw [Real.rpow_neg hkp.le] at hrhin
  have hbase := (le_div_iff₀ hn').mp (hrhin.trans hsmall)
  rw [mul_comm, ← div_eq_mul_inv] at hbase
  have hncap := (div_le_iff₀ hp).mp hbase
  have hlarge : (n:ℝ)+1 < (2:ℝ)^7*(k:ℝ)^(133/10:ℝ) := by
    linarith only [hncap, hone]
  have hlog := Real.log_lt_log (show (0:ℝ) < (n:ℝ)+1 by positivity) hlarge
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_rpow hkp] at hlog
  have hklog := Real.log_lt_log hkp
    (show (k:ℝ) < (2:ℝ)^(j+2) by exact_mod_cast hkcap)
  rw [Real.log_pow] at hklog
  push_cast at hlog hklog
  apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  linarith only [hlog, hklog]

/-- The right side of the height bound grows by less than a factor of two
per dyadic band, starting already below 2^73. -/
theorem rhinDyadicTail (j : ℕ) (hj : 73 ≤ j) :
    6850000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) < (2:ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, show (73:ℝ) ≤ j by exact_mod_cast hj]

/-- Rhin's bound is an explicit premise; the induction on dyadic bands,
the 93-run geometric sum and the last numerical cutoff are proved here. -/
theorem rhinCutoff93 (n k d : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ 2*d)
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 93/(n:ℝ))
    (hheight : (d:ℝ) ≤ geoReal (317/200:ℝ) 93 *
      (Real.log ((n:ℝ)+1) / Real.log 2)) :
    d < 7000000000000000000000 := by
  let j := d.log2
  have hd : d ≠ 0 := by omega
  have hlo : 2^j ≤ d := Nat.log2_self_le hd
  have hhi : d < 2^(j+1) := Nat.lt_log2_self
  have hkcap : k < 2^(j+2) := by
    rw [pow_succ]
    omega
  have hlog := rhinHeightBound n k j L hn hk hkcap hrhin hsmall
  have hgeo := geoNonneg (317/200:ℝ) (by norm_num) 93
  have hbound : (d:ℝ) ≤ 6850000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) :=
    hheight.trans ((mul_le_mul_of_nonneg_left hlog.le hgeo).trans
      (mul_le_mul_of_nonneg_right geo93Bound (by positivity)))
  have hlast : j ≤ 72 := by
    by_contra! h
    have hbad := hbound.trans_lt (rhinDyadicTail j (by omega))
    exact (not_lt_of_ge (show (2:ℝ)^j ≤ d by exact_mod_cast hlo)) hbad
  have hcap : (d:ℝ) < 7000000000000000000000 := by
    linarith only [hbound, show (j:ℝ) ≤ 72 by exact_mod_cast hlast]
  exact_mod_cast hcap

/-- The specialization of Rhin used here, stated by Rozier--Terracol,
Proposition 6.3 (arXiv:2502.00948v5). This is a hypothesis, not an axiom. -/
def PublishedRhin : Prop :=
  ∀ k d : ℕ, 2 ≤ k → d ≤ k → (k:ℝ)^(-(133/10:ℝ)) ≤ |logGap k d|

private theorem oddCountPrefix (n j k : ℕ) (hj : j ≤ k) :
    oddCount n j ≤ oddCount n k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [oddCount]
    exact ih.trans (Nat.le_add_right _ _)

private theorem oddCountLength (n k : ℕ) : oddCount n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    omega

theorem crossingLengthBounds (n k : ℕ) (cross : FirstCrossing n k)
    (hd : oddCount n k ≠ 0) : 2 ≤ k ∧ k ≤ 2 * oddCount n k := by
  have hodd := oddCountLength n k
  constructor
  · by_contra! hh
    have h1 : k = 1 := by omega
    have h2 : oddCount n k = 1 := by omega
    have hbad := cross.1
    rw [h2, h1] at hbad
    omega
  · by_contra! hh
    have h1 := cross.2 (2*oddCount n k) hh
    have h2 := Nat.pow_le_pow_right (by decide : 3 > 0)
      (oddCountPrefix n (2*oddCount n k) k hh.le)
    rw [Nat.pow_mul] at h1
    exact (not_lt_of_ge (h1.trans h2)) (Nat.pow_lt_pow_left (by decide) hd)

/-- First-crossing interface. Both budget hypotheses follow from run
analysis; only the explicitly named external bound concerns logarithms. -/
theorem crossingCutoff93 (rhin : PublishedRhin) (n k : ℕ)
    (hn : 1 ≤ n) (cross : FirstCrossing n k)
    (hsmall : (n:ℝ)*logGap k (oddCount n k) ≤ 93)
    (hheight : (oddCount n k:ℝ) ≤ height n * geoReal (317/200:ℝ) 93) :
    oddCount n k < 7000000000000000000000 := by
  by_cases hzero : oddCount n k = 0
  · rw [hzero]; decide
  obtain ⟨hk, hkd⟩ := crossingLengthBounds n k cross hzero
  have hr := rhin k (oddCount n k) hk (oddCountLength n k)
  have hg : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  rw [abs_of_pos hg] at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := (le_div_iff₀ hn').mpr ((mul_comm _ _).le.trans hsmall)
  rw [mul_comm] at hheight
  exact rhinCutoff93 n k (oddCount n k) (logGap k (oddCount n k))
    hn (by omega) hkd hr hs hheight

end Terras93
