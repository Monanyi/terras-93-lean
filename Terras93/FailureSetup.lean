import Terras93.LogBudget
import Terras93.LogGap

namespace Terras93

/-- The specific finite external input from Rozier--Terracol, Corollary 5.4. -/
def PublishedSeedRange : Prop :=
  ∀ n k : Nat, 2 ≤ n → n ≤ 28*10^18 → FirstCrossing n k → orbit n k < n

/-- Bařina's all-smaller-seed record property, including the exhibited witness
at the record seed. This is an explicit external input, not assumed by Lean. -/
def PublishedRecordBound : Prop :=
  ∀ n t : Nat, 2 ≤ n → n ≤ recordSeed → orbit n t ≤ recordPeak

structure FailureData (n k : Nat) where
  starts : List Nat
  blocks : BlocksCore n (orbit n k) k (oddCount n k) starts
  count : runCount n k = starts.length
  nonempty : starts ≠ []
  startBounds : ∀ x ∈ starts, n ≤ x ∧ ∃ t < k, orbit n t = x

theorem getFailureData {n k : Nat}
    (hn : 2 ≤ n) (cross : FirstCrossing n k) (fail : n ≤ orbit n k) :
    Nonempty (FailureData n k) := by
  obtain ⟨starts, h1, h2, h3, h4⟩ := BlocksCore.failureBlocks hn cross fail
  exact ⟨⟨starts,h1,h2,h3,h4⟩⟩

theorem reciprocalBound {n : Nat} (hn : 0 < n) (starts : List Nat)
    (lower : ∀ x ∈ starts, n ≤ x) :
    (starts.map fun (x : Nat) => (1:ℝ)/x).sum ≤ (starts.length:ℝ)/n := by
  induction starts with
  | nil => simp
  | cons x xs ih =>
    have hnx : (n:ℝ) ≤ (x:ℝ) := by exact_mod_cast lower x (by simp)
    have hnR : (0:ℝ)<n := by exact_mod_cast hn
    have minor := one_div_le_one_div_of_le hnR hnx
    have major := ih (fun x hx => lower x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_div]
    linarith

theorem runProductBound {n k : Nat} (data : FailureData n k)
    (hn : 0 < n) (fail : n ≤ orbit n k) :
    (n:ℝ)*logGap k (oddCount n k) < runCount n k := by
  have h := failureLogBudget data.blocks.toBlocks data.nonempty hn fail
  have rb := reciprocalBound hn data.starts (fun x hx => (data.startBounds x hx).1)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  calc
    (n:ℝ)*logGap k (oddCount n k) < (n:ℝ)*((data.starts.length:ℝ)/n) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h rb) hp
    _ = runCount n k := by rw [data.count]; field_simp

theorem blocksOddCap {n y k d H : Nat} {starts : List Nat}
    (blocks : BlocksCore n y k d starts) (bounded : ∀ x ∈ starts, x+1 < 2^H) :
    d ≤ H*starts.length := by
  induction blocks with
  | nil => simp
  | @cons x z y final a b k d starts hx hy ha hb ho he tail ih =>
    have h := bounded x (by simp)
    obtain ⟨u,hu,eq,_⟩ := AuditLocal.odd_factor ho
    have first := (AuditLocal.dyadic_bound eq hu h).1
    have tailBound := ih (fun x hx => bounded x (by simp [hx]))
    simp only [List.length_cons, Nat.mul_succ]
    omega

theorem seedAfterRecord {n k : Nat} (published : PublishedSeedRange)
    (record : PublishedRecordBound) (data : FailureData n k)
    (hn : 2 ≤ n) (cross : FirstCrossing n k) (fail : n ≤ orbit n k)
    (runs : runCount n k ≤ 93) :
    recordSeed < n := by
  have hprod := runProductBound data (by omega) fail
  have big := counterexampleLargeCount published n k hn cross fail runs
    (show (n:ℝ)*logGap k (oddCount n k) ≤ runCount n k from hprod.le)
  by_contra! small
  have witnessPeak : recordPeak+1 < 2^139 := by decide +kernel
  have all : ∀ x ∈ data.starts, x+1 < 2^139 := by
    intro x hx
    obtain ⟨t,_,eq⟩ := (data.startBounds x hx).2
    have cap := record n t hn small
    omega
  have dd := blocksOddCap data.blocks all
  rw [← data.count] at dd
  omega

end Terras93
