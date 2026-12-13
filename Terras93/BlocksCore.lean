import Terras93.Definitions
import Terras93.Local

namespace Terras93

/-- Positive, alternating odd/even blocks. Arguments record the initial
    and final values, total length, odd-step count and ordered odd starts. -/
inductive BlocksCore : Nat → Nat → Nat → Nat → List Nat → Prop
  | nil (x : Nat) : BlocksCore x x 0 0 []
  | cons {x z y final a b k d : Nat} {starts : List Nat}
      (hx : 0 < x) (hy : 0 < y) (ha : 1 ≤ a) (hb : 1 ≤ b)
      (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y)
      (tail : BlocksCore y final k d starts) :
      BlocksCore x final (a+b+k) (a+d) (x::starts)

namespace BlocksCore

/-- First change of parity in the interval [i,k), or k if there is none. -/
theorem parityCut {n p i k : Nat} (hi : i < k) (hp : orbit n i % 2 = p) :
    ∃ j, i < j ∧ j ≤ k ∧
      (∀ t, i ≤ t → t < j → orbit n t % 2 = p) ∧
      (j < k → orbit n j % 2 ≠ p) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : i = k
    · refine ⟨k+1, hi, Nat.le_refl _, ?_, by omega⟩
      intro t ht ht'
      rw [show t = i by omega]
      exact hp
    obtain ⟨j,hj,hk,hs,hc⟩ := ih (by omega)
    by_cases hl : j < k
    · exact ⟨j,hj,by omega,hs,fun _ => hc hl⟩
    have ej : j = k := by omega
    subst j
    by_cases h : orbit n k % 2 = p
    · refine ⟨k+1,hi,Nat.le_refl _,?_,by omega⟩
      intro t ht ht'
      by_cases et : t = k
      · rw [et]; exact h
      · exact hs t ht (by omega)
    · exact ⟨k,hj,by omega,hs,fun _ => h⟩

theorem intervalRun {n p i j : Nat} (hij : i ≤ j)
    (hp : ∀ t, i ≤ t → t < j → orbit n t % 2 = p) :
    AuditLocal.run p (j-i) (orbit n i) (orbit n j) := by
  generalize h : j-i = len
  induction len generalizing i with
  | zero =>
    have he : i = j := by omega
    rw [he]; rfl
  | succ len ih =>
    exact ⟨hp i (Nat.le_refl _) (by omega),
      ih (i := i+1) (by omega) (fun t ht => hp t (by omega)) (by omega)⟩

theorem evenCounts {n i j : Nat} (hij : i ≤ j)
    (hp : ∀ t, i ≤ t → t < j → orbit n t % 2 = 0) :
    oddCount n j = oddCount n i ∧ runCount n j = runCount n i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; simp
  | succ j ih =>
    by_cases h : i = j+1
    · subst i; simp
    have hs := hp j (by omega) (by omega)
    obtain ⟨ho,hr⟩ := ih (by omega) (fun t ht ht' => hp t ht (by omega))
    simp [oddCount, runCount, startsOddRun, hs, ho, hr]

theorem oddCounts {n i j : Nat} (hij : i < j)
    (prev : i = 0 ∨ orbit n (i-1) % 2 = 0)
    (hp : ∀ t, i ≤ t → t < j → orbit n t % 2 = 1) :
    oddCount n j = oddCount n i + (j-i) ∧ runCount n j = runCount n i + 1 := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := hp j (by omega) (by omega)
    by_cases h : i = j
    · subst i
      have hstart : startsOddRun n j = true := by simp [startsOddRun, hs, prev]
      simp [oddCount, runCount, hs, hstart]
    obtain ⟨ho,hr⟩ := ih (by omega) (fun t ht ht' => hp t ht (by omega))
    have hprev := hp (j-1) (by omega) (by omega)
    have hj : j ≠ 0 := by omega
    simp [oddCount, runCount, startsOddRun, hs, ho, hr, hprev, hj]
    omega

/-- Decompose a suffix beginning on an odd-run boundary. All starts
    are backed by indices on the original orbit strictly before k. -/
theorem decomposeSuffix {n i k : Nat} (hn : 0 < n) (hki : i ≤ k)
    (prev : i = 0 ∨ orbit n (i-1) % 2 = 0)
    (first : i < k → orbit n i % 2 = 1)
    (last : orbit n (k-1) % 2 = 0) :
    ∃ starts : List Nat,
      BlocksCore (orbit n i) (orbit n k) (k-i) (oddCount n k - oddCount n i) starts ∧
      runCount n k = runCount n i + starts.length ∧
      oddCount n i ≤ oddCount n k ∧
      ∀ x ∈ starts, ∃ t, i ≤ t ∧ t < k ∧ orbit n t = x := by
  generalize h : k-i = len
  induction len using Nat.strongRecOn generalizing i with
  | ind len ih =>
    by_cases e : i = k
    · subst i
      have hl : len = 0 := by omega
      rw [hl, Nat.sub_self]
      exact ⟨[], .nil _, by simp⟩
    have hik : i < k := by omega
    obtain ⟨j, hij, hjk, odds, change₁⟩ := parityCut hik (first hik)
    have hjk' : j < k := by
      by_cases he : j = k
      · subst j
        have := odds (k-1) (by omega) (by omega)
        omega
      · omega
    have hj0 : orbit n j % 2 = 0 := by have := change₁ hjk'; omega
    obtain ⟨l, hjl, hlk, evens, change₂⟩ := parityCut hjk' hj0
    have hlprev : orbit n (l-1) % 2 = 0 := evens (l-1) (by omega) (by omega)
    have hlstart : l < k → orbit n l % 2 = 1 := by
      intro he; have := change₂ he; omega
    obtain ⟨tail, htail, hrun, hodd, hmem⟩ :=
      ih (k-l) (by omega) (i := l) hlk (.inr hlprev) hlstart rfl
    obtain ⟨hodds, hruns⟩ := oddCounts hij prev odds
    obtain ⟨heven, hno⟩ := evenCounts (by omega : j ≤ l) evens
    refine ⟨(orbit n i)::tail, ?_, ?_, by omega, ?_⟩
    · rw [show len = (j-i)+(l-j)+(k-l) by omega,
          show oddCount n k - oddCount n i = (j-i) + (oddCount n k - oddCount n l) by omega]
      exact .cons (orbitPositive n i hn) (orbitPositive n l hn) (by omega) (by omega)
        (intervalRun (by omega : i ≤ j) odds)
        (intervalRun (by omega : j ≤ l) evens) htail
    · simp only [List.length_cons]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with heq | hin
      · exact ⟨i, Nat.le_refl _, hik, heq.symm⟩
      · obtain ⟨t,ht,htk,htx⟩ := hmem x hin
        exact ⟨t, by omega, htk, htx⟩

theorem nil_steps {x y k d : Nat} (h : BlocksCore x y k d []) : k = 0 := by
  cases h; rfl

/-- Match exactly the step count, odd count and odd-run count of an
    orbit segment with odd first and even last input. -/
theorem decompose {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (first : n % 2 = 1) (last : orbit n (k-1) % 2 = 0) :
    ∃ starts : List Nat,
      BlocksCore n (orbit n k) k (oddCount n k) starts ∧
      runCount n k = starts.length ∧ starts ≠ [] ∧
      ∀ x ∈ starts, ∃ t < k, orbit n t = x := by
  obtain ⟨starts, hblocks, hcount, _, hmem⟩ :=
    decomposeSuffix hn (Nat.zero_le k) (.inl rfl) (fun _ => first) last
  simp only [orbit, Nat.sub_zero, oddCount, runCount, Nat.zero_add] at hblocks hcount
  refine ⟨starts, hblocks, hcount, ?_, ?_⟩
  · intro he
    subst starts
    exact Nat.ne_of_gt hk (nil_steps hblocks)
  · intro x hx
    obtain ⟨i, _, hi, he⟩ := hmem x hx
    exact ⟨i, hi, he⟩

theorem failureBlocks {n k : Nat} (hn : 2 ≤ n) (cross : FirstCrossing n k)
    (fail : n ≤ orbit n k) :
    ∃ starts : List Nat,
      BlocksCore n (orbit n k) k (oddCount n k) starts ∧
      runCount n k = starts.length ∧ starts ≠ [] ∧
      ∀ x ∈ starts, n ≤ x ∧ ∃ t < k, orbit n t = x := by
  have hk : 0 < k := by
    cases k with
    | zero => have h := cross.1; simp [oddCount] at h
    | succ => omega
  have first : n % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · have ⟨h1,hd⟩ := evenStartsDescend n hn he
      by_cases heq : k = 1
      · subst k; omega
      · have := cross.2 1 (by omega)
        exact False.elim (Nat.not_lt_of_le this h1.1)
    · exact ho
  have last : orbit n (k-1) % 2 = 0 := by
    cases k with
    | zero => omega
    | succ i => exact lastInputEven n i cross
  obtain ⟨starts, hblocks, hcount, hne, hmem⟩ :=
    decompose (by omega : 0 < n) hk first last
  refine ⟨starts,hblocks,hcount,hne,?_⟩
  intro x hx
  obtain ⟨t,ht,rfl⟩ := hmem x hx
  exact ⟨prefixAbove n t (cross.2 t ht), t, ht, rfl⟩

end BlocksCore
end Terras93
