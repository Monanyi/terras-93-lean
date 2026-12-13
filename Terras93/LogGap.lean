import Terras93.Farey
import Terras93.Certificates
import Terras93.LogFence

namespace Terras93

/-- An exact rational bracket implies a quantitative bound on the
unscaled logarithmic gap. The row is ordered upper, then lower. -/
theorem logGapOfRow (P Q p q C T k d : ℕ)
    (hdet : P*q = p*Q+1) (hQ : 0 < Q) (hq : 0 < q) (hcap : d < Q+q)
    (hlo : p*logTwoHi < q*logThreeLo)
    (hhi : C*Q*logThreeHi + T*logScale < C*P*logTwoLo)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (T:ℝ) < (C:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) := by
  have hs : 0 < (logScale:ℝ) := by unfold logScale; positivity
  have hA := mul_pos hs (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  have hg : 0 < (k:ℝ)*(logScale*Real.log 2) - d*(logScale*Real.log 3) := by
    linarith only [mul_pos hs hgap]
  have h := fareyGuard P Q p q k d logTwoLo logTwoHi logThreeLo logThreeHi
    C (T*logScale) ((logScale:ℝ)*Real.log 2) ((logScale:ℝ)*Real.log 3)
    hdet hQ hq hcap hlo hhi hA logTwoFence.1 logTwoFence.2.le
    logThreeFence.1 logThreeFence.2.le hg
  rw [Nat.cast_mul] at h
  apply (mul_lt_mul_iff_left₀ hs).mp
  linarith only [h]

theorem logGapRow1 (k d : ℕ) (hd : d < 7000000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (209:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 325919355854421968365 205632218873398596256
    12261796429850908150604 7736332199829210068325
    (1000*recordSeed) 209 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow2 (k d : ℕ) (hd : d < 205200000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (8020:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 123139092617126647266 77692117359936589403
    202780263237295321099 127940101513462006853
    (1000*recordSeed) 8020 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow3 (k d : ℕ) (hd : d < 52100000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (23800:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 43497921996957973433 27444133206411171953
    79641170620168673833 50247984153525417450
    (1000*recordSeed) 23800 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow4 (k d : ℕ) (hd : d < 825000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (357000:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 630118245525664765 397560349370386783
    6724555128221608268 4242721909926539673
    (1000*recordSeed) 357000 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h


/-- Single lower approximant: if the unscaled log gap is small enough,
then the count of odd steps must already exceed D. -/
theorem logGapLargeCountOfRow (p q X H D k d : ℕ)
    (hq : 0 < q) (hlo : p*logTwoHi < q*logThreeLo)
    (hguard : q*H*logScale + D*X*q*logThreeHi < X*logTwoLo + D*X*p*logTwoLo)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3)
    (hsmall : (X:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) ≤ H) :
    D < d := by
  let A := (logScale:ℝ)*Real.log 2
  let B := (logScale:ℝ)*Real.log 3
  have hs : 0 < (logScale:ℝ) := by unfold logScale; positivity
  have hA : 0 < A := mul_pos hs (Real.log_pos (show (1:ℝ) < 2 by norm_num))
  have ha : (logTwoLo:ℝ) ≤ A := logTwoFence.1
  have hb : B ≤ (logThreeHi:ℝ) := logThreeFence.2.le
  have hlower : 0 < (q:ℝ)*B-p*A := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hlo
    push_cast at h
    have h1 : (p:ℝ)*A ≤ (p:ℝ)*logTwoHi :=
      mul_le_mul_of_nonneg_left logTwoFence.2.le (Nat.cast_nonneg p)
    have h2 : (q:ℝ)*logThreeLo ≤ (q:ℝ)*B :=
      mul_le_mul_of_nonneg_left logThreeFence.1 (Nat.cast_nonneg q)
    linarith only [h, h1, h2]
  have hg : 0 < (k:ℝ)*A - d*B := by
    unfold A B
    linarith only [mul_pos hs hgap]
  have hsmall' : (X:ℝ)*((k:ℝ)*A - d*B) ≤ (H:ℝ)*logScale := by
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left hsmall hs.le]
  have hfirst := fareyLowerBound p q k d A B (by omega) (by omega) hA
  simp only [Int.cast_natCast] at hfirst
  have hlinear := mul_le_mul_of_nonneg_left (hfirst hlower hg) (Nat.cast_nonneg (α := ℝ) X)
  have hguard' := (Nat.cast_lt (α := ℝ)).mpr hguard
  push_cast at hguard'
  by_contra! hd
  have hdiff := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd) hlower.le)
    (Nat.cast_nonneg (α := ℝ) X)
  have he := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg q))
      (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)))
    (show (0:ℝ) ≤ D*(X:ℝ) by positivity)
  have hl := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg X)
  have hu := mul_le_mul_of_nonneg_left hsmall' (Nat.cast_nonneg q)
  linarith only [hguard', hlinear, hdiff, he, hl, hu]

/-- Initial convergent of the 93-run argument. No external verification
is used here: the small-gap hypothesis is explicit. -/
theorem logGapLargeCount (k d : ℕ)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3)
    (hsmall : (28*10^18:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) ≤ 93) :
    127000000000000000 < d := by
  apply logGapLargeCountOfRow 9881527843552324 6234549927241963
    (28*10^18) 93 127000000000000000 k d (by decide)
    (by decide +kernel) (by decide +kernel) hgap
  norm_num at hsmall ⊢
  exact hsmall

theorem firstCrossingLogGap (n k : ℕ) (hc : FirstCrossing n k) :
    0 < (k:ℝ)*Real.log 2 - (oddCount n k : ℝ)*Real.log 3 := by
  have hpow : (3:ℝ)^oddCount n k < (2:ℝ)^k := by exact_mod_cast hc.1
  have hl := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  exact sub_pos.mpr hl

/-- Application to a hypothetical counterexample. The finite verification
of Rozier--Terracol and the run-sum estimate remain explicit inputs. -/
theorem counterexampleLargeCount
    (hVerified : ∀ a j : ℕ, 2 ≤ a → a ≤ 28*10^18 →
      FirstCrossing a j → orbit a j < a)
    (n k : ℕ) (hn : 2 ≤ n) (hc : FirstCrossing n k) (hnodrop : n ≤ orbit n k)
    (hs : runCount n k ≤ 93)
    (hruns : (n:ℝ)*((k:ℝ)*Real.log 2 - (oddCount n k:ℝ)*Real.log 3) ≤ runCount n k) :
    127000000000000000 < oddCount n k := by
  have hn' : 28*10^18 < n :=
    lt_of_not_ge (fun h => (not_lt_of_ge hnodrop) (hVerified n k hn h hc))
  have hb : (28*10^18:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'.le
  have hg := firstCrossingLogGap n k hc
  apply logGapLargeCount k (oddCount n k) hg
  exact (mul_le_mul_of_nonneg_right hb hg.le).trans
    (hruns.trans (by exact_mod_cast hs))

end Terras93
