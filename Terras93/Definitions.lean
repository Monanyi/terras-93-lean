import Std

namespace Terras93

def step (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def orbit (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => step (orbit n k)

def oddCount (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddCount n k + orbit n k % 2

def startsOddRun (n i : Nat) : Bool :=
  orbit n i % 2 == 1 && (i == 0 || orbit n (i - 1) % 2 == 0)

def runCount (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => runCount n k + if startsOddRun n k then 1 else 0

def FirstCrossing (n k : Nat) : Prop :=
  3 ^ oddCount n k < 2 ^ k ∧ ∀ j < k, 2 ^ j ≤ 3 ^ oddCount n j

/-- The target proposition only. This is not currently a Lean theorem. -/
def Target93 : Prop :=
  ∀ n k : Nat, 2 ≤ n → FirstCrossing n k → runCount n k ≤ 93 → orbit n k < n

theorem stepEven (n : Nat) (h : n % 2 = 0) : step n = n / 2 := by
  simp [step, h]

theorem stepOdd (n : Nat) (h : n % 2 = 1) : step n = (3 * n + 1) / 2 := by
  simp [step, h]

theorem stepPositive (n : Nat) (h : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem orbitPositive (n k : Nat) (h : 0 < n) : 0 < orbit n k := by
  induction k with
  | zero => exact h
  | succ k ih => exact stepPositive (orbit n k) ih

theorem evenStartsDescend (n : Nat) (hn : 2 ≤ n) (he : n % 2 = 0) :
    FirstCrossing n 1 ∧ orbit n 1 < n := by
  constructor
  · constructor
    · simp [oddCount, orbit, he]
    · intro j hj
      have : j = 0 := by omega
      subst j
      simp [oddCount]
  · simp [orbit, stepEven n he]
    omega

def offset (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if orbit n k % 2 = 0 then offset n k
    else 3 * offset n k + 2 ^ k

theorem doubleStep (x : Nat) :
    2 * step x = 3 ^ (x % 2) * x + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp [stepEven x h, h]
    omega
  · simp [stepOdd x h, h]
    omega

/-- Standard affine formula for the nth orbit, proved within Lean. -/
theorem affineFormula (n k : Nat) :
    2 ^ k * orbit n k = 3 ^ oddCount n k * n + offset n k := by
  induction k with
  | zero => simp [orbit, oddCount, offset]
  | succ k ih =>
    have e : 2 * step (orbit n k) =
        3 ^ (orbit n k % 2) * orbit n k + orbit n k % 2 := doubleStep _
    calc
      2 ^ (k + 1) * orbit n (k + 1) =
          2 ^ k * (2 * step (orbit n k)) := by
            simp [orbit, Nat.pow_succ, Nat.mul_assoc]
      _ = 3 ^ (orbit n k % 2) * (2 ^ k * orbit n k) +
          2 ^ k * (orbit n k % 2) := by
            rw [e, Nat.mul_add]
            ac_rfl
      _ = 3 ^ oddCount n (k + 1) * n + offset n (k + 1) := by
            rw [ih]
            rcases Nat.mod_two_eq_zero_or_one (orbit n k) with h | h
            · simp [offset, oddCount, h]
            · simp [offset, oddCount, h, Nat.pow_succ, Nat.mul_add]
              ac_rfl

theorem prefixAbove (n k : Nat) (h : 2 ^ k ≤ 3 ^ oddCount n k) :
    n ≤ orbit n k := by
  have e := affineFormula n k
  have bound : 2 ^ k * n ≤ 2 ^ k * orbit n k := calc
    2 ^ k * n ≤ 3 ^ oddCount n k * n := Nat.mul_le_mul_right n h
    _ ≤ 3 ^ oddCount n k * n + offset n k := Nat.le_add_right _ _
    _ = 2 ^ k * orbit n k := e.symm
  exact Nat.le_of_mul_le_mul_left bound (Nat.pow_pos (by decide))

theorem lastInputEven (n k : Nat) (h : FirstCrossing n (k + 1)) :
    orbit n k % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one (orbit n k) with he | ho
  · exact he
  · have hb := h.2 k (Nat.lt_succ_self k)
    have hc := h.1
    simp [oddCount, ho, Nat.pow_succ] at hc
    omega

theorem descentIff (n k : Nat) :
    orbit n k < n ↔ 3 ^ oddCount n k * n + offset n k < 2 ^ k * n := by
  rw [← affineFormula]
  exact (Nat.mul_lt_mul_left (Nat.pow_pos (a := 2) (n := k) (by decide))).symm

end Terras93
