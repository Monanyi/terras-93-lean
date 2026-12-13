import Terras93.FailureSetup

namespace Terras93

theorem blockStartMem {n y k d : Nat} {s : List Nat}
    (path : BlocksCore n y k d s) (nonempty : s ≠ []) : n ∈ s := by
  cases path with
  | nil => exact (nonempty rfl).elim
  | cons => simp

theorem blockOddPositive {n y k d : Nat} {s : List Nat}
    (path : BlocksCore n y k d s) (nonempty : s ≠ []) : 0 < d := by
  cases path with
  | nil => exact (nonempty rfl).elim
  | cons _ _ ha _ _ _ _ => omega

theorem firstStarts {n k : Nat} (data : FailureData n k) : n ∈ data.starts :=
  blockStartMem data.blocks data.nonempty

theorem positiveOddCount {n k : Nat} (data : FailureData n k) : 0 < oddCount n k :=
  blockOddPositive data.blocks data.nonempty

theorem lengthVsOdds {n k : Nat} (data : FailureData n k)
    (cross : FirstCrossing n k) : k ≤ 2*oddCount n k := by
  have pos := positiveOddCount data
  cases k with
  | zero => simp [oddCount] at pos
  | succ k =>
    have last := lastInputEven n k cross
    have same : oddCount n (k+1) = oddCount n k := by simp [oddCount,last]
    have pre :=  cross.2 k (Nat.lt_succ_self k)
    have dpos : 0 < oddCount n k := by omega
    have less : 3^oddCount n k < 4^oddCount n k :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    have eq : 4^oddCount n k = 2^(2*oddCount n k) := by rw [Nat.pow_mul]
    have lt : 2^k < 2^(2*oddCount n k) := lt_of_le_of_lt pre (by simpa only [eq] using less)
    have lt' : k < 2*oddCount n k := by
      by_contra! neg
      exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide) neg)) lt
    omega

def belowHeight (H x : Nat) : Bool := decide (x+1 < 2^H)

private theorem budgetFlags (l : List Nat) (p : Nat → Bool) (f : Nat → ℝ) (A B : ℝ)
    (h : ∀ x ∈ l, f x ≤ if p x then A else B) :
    (l.map f).sum ≤ ((l.filter p).length:ℝ)*A +
                      ((l.length-(l.filter p).length:Nat):ℝ)*B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    have lim := List.length_filter_le p xs
    cases hp : p x with
    | false =>
      simp only [hp, Bool.false_eq_true, if_false] at a
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, Bool.false_eq_true,
        if_false, List.length_cons, Nat.succ_sub lim, Nat.cast_succ]
      linarith
    | true =>
      simp only [hp, if_true] at a
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, if_true,
        List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.cast_succ]
      linarith

private theorem scaleSum (l : List Nat) (X : Nat) :
    (X:ℝ)*(l.map fun (x:Nat) => (1:ℝ)/x).sum =
      (l.map fun (x:Nat) => (X:ℝ)/x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih, mul_one_div]

/-- General threshold accounting: at most r contributions from starts below the
cutoff receive the larger bound X/F; all others receive X/(2^H−1). -/
theorem scaledShortStarts {n k H F r : Nat} (data : FailureData n k)
    (hn : 0 < n) (failure : n ≤ orbit n k)
    (count : data.starts.length ≤ 93) (fpos : 0 < F) (hpos : 0 < H)
    (lower : ∀ x ∈ data.starts, F ≤ x)
    (few : (data.starts.filter (belowHeight H)).length ≤ r) :
    (recordSeed:ℝ)*logGap k (oddCount n k) <
      (r:ℝ)*((recordSeed:ℝ)/F) + 93*((recordSeed:ℝ)/((2^H-1:Nat):ℝ)) := by
  have basic := failureLogBudget data.blocks.toBlocks data.nonempty hn failure
  have lead := mul_lt_mul_of_pos_left basic (show (0:ℝ) < recordSeed by norm_num [recordSeed])
  rw [scaleSum] at lead
  apply lt_of_lt_of_le lead
  let X := recordSeed
  let C := 2^H-1
  have cp : 0 < C := by
    have h : 1 < (2:Nat)^H := by
      simpa only [pow_zero] using (Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) hpos)
    dsimp [C]
    omega
  have bounds : ∀ x ∈ data.starts, (X:ℝ)/x ≤
      if belowHeight H x then (X:ℝ)/F else (X:ℝ)/C := by
    intro x hx
    by_cases h : x+1 < 2^H
    · simp only [belowHeight, h, decide_true, if_true]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast fpos)
        (by exact_mod_cast lower x hx)
    · simp only [belowHeight, h, decide_false, Bool.false_eq_true, if_false]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast cp)
        (by exact_mod_cast (show C ≤ x by dsimp [C]; omega))
  apply le_trans (budgetFlags data.starts (belowHeight H) (fun x => (X:ℝ)/x)
    ((X:ℝ)/F) ((X:ℝ)/C) bounds)
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast few) (by positivity)
  · have hlen := Nat.le_trans (Nat.sub_le data.starts.length (data.starts.filter (belowHeight H)).length) count
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)

end Terras93
