import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Terras93.Local
import Terras93.BlocksCore

namespace Terras93

noncomputable def logGap (k d : Nat) : ℝ :=
  (k : ℝ)*Real.log 2 - (d : ℝ)*Real.log 3

theorem blockLogBudget {a b x z y : Nat}
    (hx : 0 < x) (hy : 0 < y)
    (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y) :
    logGap (a+b) a + (Real.log y - Real.log x) < 1 / (x : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hyR : (0 : ℝ) < y := by exact_mod_cast hy
  have hOdd : (3:ℝ)^a*((x:ℝ)+1)=(2:ℝ)^a*((z:ℝ)+1) := by
    exact_mod_cast AuditLocal.odd_scale oddRun
  have hEven : (z:ℝ)=(2:ℝ)^b*(y:ℝ) := by
    exact_mod_cast AuditLocal.even_scale evenRun
  let t := ((2:ℝ)/3)^a
  have htp : 0 < t := by dsimp [t]; positivity
  have htle : t ≤ 1 := by dsimp [t]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have htpow : (3:ℝ)^a*t=(2:ℝ)^a := by
    dsimp [t]
    rw [div_pow]
    field_simp
  let r := 1 + (1-t)/(x:ℝ)
  have hr : 0 < r := by
    dsimp [r]
    have : (0:ℝ) ≤ (1-t)/(x:ℝ) := div_nonneg (by linarith) hxR.le
    linarith
  have hxmul : (x:ℝ)*r = (x:ℝ)+1-t := by
    dsimp [r]
    field_simp
    ring
  have eq : (2:ℝ)^(a+b)*(y:ℝ) = (3:ℝ)^a*((x:ℝ)*r) := by
    rw [hEven] at hOdd
    rw [pow_add, hxmul]
    nlinarith only [hOdd, htpow]
  have hlog := congrArg Real.log eq
  rw [Real.log_mul (by positivity) hyR.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hxR.ne' hr.ne', Real.log_pow, Real.log_pow] at hlog
  have hle := Real.log_le_sub_one_of_pos hr
  have htdiv : 0 < t/(x:ℝ) := div_pos htp hxR
  have hxpart : r-1 < 1/(x:ℝ) := by
    dsimp [r]
    rw [sub_div]
    linarith
  unfold logGap
  simp only [Nat.cast_add] at hlog ⊢
  linarith

/-- Alternating adjacent odd/even blocks, with explicit positive endpoints. -/
inductive Blocks : Nat → Nat → Nat → Nat → List Nat → Prop
  | nil (x : Nat) : Blocks x x 0 0 []
  | cons {x z y final a b k d : Nat} {starts : List Nat}
      (hx : 0 < x) (hy : 0 < y)
      (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y)
      (tail : Blocks y final k d starts) :
      Blocks x final (a+b+k) (a+d) (x::starts)

theorem BlocksCore.toBlocks {x y k d : Nat} {starts : List Nat}
    (h : BlocksCore x y k d starts) : Blocks x y k d starts := by
  induction h with
  | nil => exact .nil _
  | cons hx hy _ _ ho he _ ih => exact .cons hx hy ho he ih

theorem blockPathLogBudget {n final k d : Nat} {starts : List Nat}
    (blocks : Blocks n final k d starts) :
    logGap k d + (Real.log final - Real.log n) ≤ (starts.map fun (x : Nat) => (1:ℝ)/(x:ℝ)).sum := by
  induction blocks with
  | nil => simp [logGap]
  | cons hx hy oddRun evenRun tail ih =>
    have h := blockLogBudget hx hy oddRun evenRun
    simp only [List.map_cons, List.sum_cons]
    simp only [logGap, Nat.cast_add] at *
    linarith

theorem blockPathLogBudgetStrict {n final k d : Nat} {starts : List Nat}
    (blocks : Blocks n final k d starts) (nonempty : starts ≠ []) :
    logGap k d + (Real.log final - Real.log n) < (starts.map fun (x : Nat) => (1:ℝ)/(x:ℝ)).sum := by
  cases blocks with
  | nil => exact (nonempty rfl).elim
  | cons hx hy oddRun evenRun tail =>
    have h := blockLogBudget hx hy oddRun evenRun
    have ih := blockPathLogBudget tail
    simp only [List.map_cons, List.sum_cons]
    simp only [logGap, Nat.cast_add] at *
    linarith

theorem failureLogBudget {n final k d : Nat} {starts : List Nat}
    (blocks : Blocks n final k d starts) (nonempty : starts ≠ [])
    (pos : 0 < n) (failure : n ≤ final) :
    logGap k d < (starts.map fun (x : Nat) => (1:ℝ)/(x:ℝ)).sum := by
  have h := blockPathLogBudgetStrict blocks nonempty
  have hlog : Real.log (n:ℝ) ≤ Real.log (final:ℝ) :=
    Real.strictMonoOn_log.monotoneOn (by change (0:ℝ) < n; exact_mod_cast pos)
      (by change (0:ℝ) < final; exact_mod_cast Nat.lt_of_lt_of_le pos failure) (by exact_mod_cast failure)
  linarith

private def smallAt (C x : Nat) : Bool := decide (x < C)

private noncomputable def startWeight (X C x : Nat) : ℝ :=
  if smallAt C x then 1 else (X:ℝ)/C

private theorem sumStartWeight (X C : Nat) (starts : List Nat) :
    (starts.map (startWeight X C)).sum =
    ((starts.filter (smallAt C)).length:ℝ) +
      ((starts.length - (starts.filter (smallAt C)).length : Nat):ℝ) * ((X:ℝ)/C) := by
  induction starts with
  | nil => simp
  | cons a as ih =>
    have len : (as.filter (smallAt C)).length ≤ as.length := List.length_filter_le _ _
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    cases h : smallAt C a with
    | false =>
      simp only [startWeight, Bool.false_eq_true, if_false, List.filter_cons, h,
        Nat.succ_sub (by omega : (as.filter (smallAt C)).length ≤ as.length), Nat.cast_succ]
      ring
    | true =>
      simp only [startWeight, if_true, List.filter_cons, h, List.length_cons,
        Nat.succ_sub_succ_eq_sub, Nat.cast_succ]
      ring

/-- Scaled reciprocal budget when at most r of the starts are below C. -/
theorem scaledBudget {X C r count : Nat} {starts : List Nat}
    (floorPos : 0 < C) (base : ∀ x ∈ starts, X < x)
    (low : (starts.filter (smallAt C)).length ≤ r) (total : starts.length ≤ count) :
    (starts.map fun (x : Nat) => (X:ℝ)/(x:ℝ)).sum ≤
      (r:ℝ) + (count:ℝ)*((X:ℝ)/C) := by
  have cmp : ∀ x ∈ starts, (X:ℝ)/(x:ℝ) ≤ startWeight X C x := by
    intro x hx
    have hxx := base x hx
    have hxpos : (0:ℝ) < x := by exact_mod_cast Nat.zero_lt_of_lt hxx
    by_cases hs : x < C
    · simp [startWeight, smallAt, hs]
      apply (div_le_iff₀ hxpos).2
      simpa only [one_mul] using (show (X:ℝ) ≤ x by exact_mod_cast Nat.le_of_lt hxx)
    · simp [startWeight, smallAt, hs]
      gcongr
      exact_mod_cast Nat.le_of_not_gt hs
  apply le_trans (List.sum_le_sum cmp)
  rw [sumStartWeight]
  have hg : (0:ℝ) ≤ (X:ℝ)/C := by positivity
  apply add_le_add
  · exact_mod_cast low
  · apply mul_le_mul_of_nonneg_right _ hg
    exact_mod_cast Nat.le_trans (Nat.sub_le ..) total

end Terras93
