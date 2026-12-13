import Terras93.SetupBounds
import Terras93.RestartBudget
import Terras93.Rhin
import Terras93.SearchCoverage

/-! Kernel-only two-rise certificate. Extended from Terras93's arithmetic,
inspired by Justin Alick's two-rise chain for m-cycles. The calculation
is for finite first coefficient crossings, including nonperiodic paths.
The final theorem only assumes the three named published bounds. -/
namespace Terras93.Case95
open AuditLocal

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def maxU (H a : Nat) := 2^(H-a)-1
def gate (H a b : Nat) : Bool :=
  decide (2^b * (2^(H+21-a)-1) ≤ 3^a * maxU H a - 1)

/-- The inverse is just a candidate. Every active pair explicitly
checks it modulo the required power of two before using it. -/
def inv (a : Nat) : Nat :=
  let A := 3^a
  let m := 2^1088
  let rec go : Nat → Nat
    | 0 => 1
    | n+1 =>
      let y := go n
      y * (m + 2 - A*y % m) % m
  go 11

def test (H a b : Nat) : Bool :=
  let m := 2^(b+(H+21-a))
  decide (inv a * 3^a % m = 1) &&
    decide (maxU H a < m - inv a * (2^b-1) % m)

def good (H a : Nat) :=
  prefixChecks (gate H a) (test H a) 1 (2*H)

def batch (H l r : Nat) : Bool :=
  (List.range' l (r-l)).all (good H)

def Band (H l r : Nat) : Prop :=
  ∀ a, l ≤ a → a < r → good H a = true

theorem checked {H l r : Nat} (ok : batch H l r = true) : Band H l r := by
  intro a left right
  unfold batch at ok
  exact List.all_eq_true.mp ok a (List.mem_range'_1.mpr ⟨left, by omega⟩)

theorem join {H l m r : Nat} (left : Band H l m) (right : Band H m r) :
    Band H l r := by
  intro a h₁ h₂
  by_cases h : a < m
  · exact left a h₁ h
  · exact right a (by omega) h₂

/-- No genuine violating pair is omitted by the finite gate/fuel. -/
theorem pairCap {H a b c x p y q : Nat} (allOK : Band H 1 H)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (small : x+1 < 2^H)
    (h₁ : run 1 a x p) (h₂ : run 0 b p y) (h₃ : run 1 c y q) :
    a+c ≤ H+20 := by
  obtain ⟨u, hu, hx, hp⟩ := odd_factor h₁
  obtain ⟨v, hv, hy, _⟩ := odd_factor h₃
  obtain ⟨ha',hu'⟩ := dyadic_bound hx hu small
  have hM : u ≤ maxU H a := by unfold maxU; omega
  have eq := pair_relation hp h₂ hy
  have lo : 2^b * 2 ≤ 2^(b+c)*v := by
    rw [Nat.pow_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    calc
      2 ≤ 2^c := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hc)
      _ ≤ 2^c*v := Nat.le_mul_of_pos_right _ hv
  have hA : 3^a ≤ 2^(2*a) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hpos : 0 < (2:Nat)^(2*a) := Nat.pow_pos (by decide)
  have up : 3^a * u < 2^(2*H) := calc
    3^a * u ≤ 2^(2*a)*u := Nat.mul_le_mul_right _ hA
    _ < 2^(2*a)*2^(H-a) := Nat.mul_lt_mul_of_pos_left hu' hpos
    _ = 2^(2*a+(H-a)) := (Nat.pow_add ..).symm
    _ ≤ 2^(2*H) := Nat.pow_le_pow_right (by decide) (by omega)
  have bb : b < 2*H := by
    apply Nat.lt_of_not_ge
    intro bad
    have low : 2^(2*H) ≤ 2^b := Nat.pow_le_pow_right (by decide) bad
    rw [← eq] at lo
    omega
  by_cases h : H+21 ≤ a+c
  · have hd : 2^(b+(H+21-a)) ∣ 3^a * u + (2^b - 1) := by
      rw [eq]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b+(H+21-a) ≤ b+c))
        (Nat.dvd_mul_right _ _)
    have hp' : 0 < 3^a * u + (2^b - 1) := by
      rw [eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hv
    have hm := Nat.le_of_dvd hp' hd
    have active : ∀ j, j ≤ b → gate H a j = true := by
      intro j hj
      unfold gate
      apply decide_eq_true
      apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0 < (2:Nat)) hj))
      have hm' := Nat.mul_le_mul_left (3^a) hM
      have jpos : 0 < 2^b := Nat.pow_pos (by decide)
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
      omega
    have ok := allOK a ha ha'
    unfold good at ok
    have B := prefixChecks_sound active hb (by omega) ok
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at B
    have hsmall : u < 2^(b+(H+21-a)) := Nat.lt_of_lt_of_le hu'
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := recover hu hsmall B.1 hd
    omega
  · omega

end Terras93.Case95

namespace Terras93.Case95
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem heightStepPlain {a b x z y : Nat}
    (ylower : 2000 ≤ y) (hb : 1 ≤ b)
    (oddRun : AuditLocal.run 1 a x z) (evenRun : AuditLocal.run 0 b z y) :
    height y ≤ height x + (117/200:ℝ)*(a:ℝ) := by
  have h := heightEvenOddBundle logTwoHalf logThreeRatio ylower oddRun evenRun
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  linarith

private theorem headLower {x y k d : Nat} {s : List Nat}
    (path : BlocksCore x y k d s) (lower : ∀ z ∈ s, 2000 ≤ z) (last : 2000 ≤ y) :
    2000 ≤ x := by
  cases path with
  | nil => exact last
  | cons => exact lower _ (by simp)

theorem heightConverse {x H : Nat} (small : height x < H) : x+1 < 2^H := by
  have hl := (div_lt_iff₀ (Real.log_pos (show (1:ℝ)<2 by norm_num))).mp small
  rw [← Real.log_pow] at hl
  by_contra! hn
  have he : (2:ℝ)^H ≤ (x:ℝ)+1 := by exact_mod_cast hn
  exact (not_lt_of_ge (Real.log_le_log (by positivity) he)) hl

def Control (H s D : Nat) : Prop :=
  ∀ {x final k d : Nat} {starts : List Nat}, BlocksCore x final k d starts →
    (∀ v ∈ starts, 2000 ≤ v) → 2000 ≤ final →
    x+1 < 2^H → starts.length ≤ s → d ≤ D

/-- Two complete blocks may consume the entire path. In that case
headLower uses the endpoint bound, not an unobserved next odd start. -/
theorem peel {H J s D : Nat} (band : Band H 1 H)
    (growth : (H:ℝ) + (117/200:ℝ)*(H+20) ≤ J)
    (bound : Control J s D) : Control H (s+2) (H+20+D) := by
  intro n final k d starts path lower last small count
  cases path with
  | nil => omega
  | @cons n z1 x2 final a b k1 d1 starts1 hn hx2 ha hb ho1 he1 p1 =>
    have H1 := heightSmall small
    have all1 : ∀ x ∈ starts1, 2000 ≤ x :=
      fun x hx => lower x (by simp [hx])
    have lower2 := headLower p1 all1 last
    cases p1 with
    | nil =>
      have h : (a:ℝ)<H := lt_of_le_of_lt (oddRunHeight ho1) H1
      have hN : a < H := by exact_mod_cast h
      omega
    | @cons x2 z2 x3 final c f k2 d2 starts2 _ hx3 hc hf ho2 he2 p2 =>
      have pair := pairCap band ha hb hc small ho1 he1 ho2
      have all2 : ∀ x ∈ starts2, 2000 ≤ x :=
        fun x hx => all1 x (by simp [hx])
      have lower3 := headLower p2 all2 last
      have H2 := heightStepPlain lower2 hb ho1 he1
      have H3 := heightStepPlain lower3 hf ho2 he2
      have pairR : ((a:ℝ)+c) ≤ (H:ℝ)+20 := by exact_mod_cast pair
      have nh : height x3 < J := by linarith only [H1,H2,H3,pairR,growth]
      simp only [List.length_cons] at count
      have bd := bound p2 all2 last (heightConverse nh) (by omega)
      omega

theorem tailControl : Control 1069 85 (205632218873398596256-1674) := by
  intro n final k d starts path lower last small count
  have bd := segmentBudget path logTwoHalf logThreeRatio lower last
  have gg := geoMono (317/200:ℝ) (by norm_num) count
  have gn := geoNonneg (317/200:ℝ) (by norm_num) starts.length
  have prod := mul_le_mul_of_nonneg_right (heightSmall small).le gn
  have gprod := mul_le_mul_of_nonneg_left gg (show (0:ℝ)≤1069 by norm_num)
  have num : (1069:ℝ)*geoReal (317/200) 85 < 205632218873398596256-1673 := by
    norm_num [geoReal]
  norm_num at prod
  have x : (d:ℝ) < 205632218873398594583 := by
    linarith only [bd,prod,gprod,num]
  have d' : d < 205632218873398594583 := by exact_mod_cast x
  omega

theorem initialControl (h1 : Band 88 1 88) (h2 : Band 152 1 152)
    (h3 : Band 253 1 253) (h4 : Band 413 1 413) (h5 : Band 667 1 667) :
    Control 88 95 (205632218873398596256-1) :=
  peel h1 (J := 152) (by norm_num) (
    peel h2 (J := 253) (by norm_num) (
      peel h3 (J := 413) (by norm_num) (
        peel h4 (J := 667) (by norm_num) (
          peel h5 (J := 1069) (by norm_num) tailControl))))

theorem geo95Bound :
    geoReal (317/200:ℝ) 95 ≤ 17210000000000000000 := by
  have h := geoRealClosed (317/200:ℝ) 95
  have hnum : (317/200:ℝ)^95 - 1 ≤ (317/200-1)*17210000000000000000 := by norm_num
  linarith only [h, hnum]

private theorem rhinHeightBound (n k j : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkcap : k < 2^(j+2))
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 95/(n:ℝ)) :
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
per dyadic band, starting already below 2^74. -/
theorem rhinDyadicTail (j : ℕ) (hj : 74 ≤ j) :
    17210000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) < (2:ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, show (74:ℝ) ≤ j by exact_mod_cast hj]

/-- Rhin's bound is an explicit premise; the induction on dyadic bands,
the 95-run geometric sum and the last numerical cutoff are proved here. -/
theorem rhinCutoff95 (n k d : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ 2*d)
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 95/(n:ℝ))
    (hheight : (d:ℝ) ≤ geoReal (317/200:ℝ) 95 *
      (Real.log ((n:ℝ)+1) / Real.log 2)) :
    d < 18000000000000000000000 := by
  let j := d.log2
  have hd : d ≠ 0 := by omega
  have hlo : 2^j ≤ d := Nat.log2_self_le hd
  have hhi : d < 2^(j+1) := Nat.lt_log2_self
  have hkcap : k < 2^(j+2) := by
    rw [pow_succ]
    omega
  have hlog := rhinHeightBound n k j L hn hk hkcap hrhin hsmall
  have hgeo := geoNonneg (317/200:ℝ) (by norm_num) 95
  have hbound : (d:ℝ) ≤ 17210000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) :=
    hheight.trans ((mul_le_mul_of_nonneg_left hlog.le hgeo).trans
      (mul_le_mul_of_nonneg_right geo95Bound (by positivity)))
  have hlast : j ≤ 73 := by
    by_contra! h
    have hbad := hbound.trans_lt (rhinDyadicTail j (by omega))
    exact (not_lt_of_ge (show (2:ℝ)^j ≤ d by exact_mod_cast hlo)) hbad
  have hcap : (d:ℝ) < 18000000000000000000000 := by
    linarith only [hbound, show (j:ℝ) ≤ 73 by exact_mod_cast hlast]
  exact_mod_cast hcap

private theorem oddCountLength (n k : ℕ) : oddCount n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    omega

theorem crossingCutoff95 (rhin : PublishedRhin) (n k : ℕ)
    (hn : 1 ≤ n) (cross : FirstCrossing n k)
    (hsmall : (n:ℝ)*logGap k (oddCount n k) ≤ 95)
    (hheight : (oddCount n k:ℝ) ≤ height n * geoReal (317/200:ℝ) 95) :
    oddCount n k < 18000000000000000000000 := by
  by_cases hzero : oddCount n k = 0
  · rw [hzero]; decide
  obtain ⟨hk, hkd⟩ := crossingLengthBounds n k cross hzero
  have hr := rhin k (oddCount n k) hk (oddCountLength n k)
  have hg : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  rw [abs_of_pos hg] at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := (le_div_iff₀ hn').mpr ((mul_comm _ _).le.trans hsmall)
  rw [mul_comm] at hheight
  exact rhinCutoff95 n k (oddCount n k) (logGap k (oddCount n k))
    hn (by omega) hkd hr hs hheight

theorem logGapLargeCount (k d : ℕ)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3)
    (hsmall : (28*10^18:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) ≤ 95) :
    127000000000000000 < d := by
  apply logGapLargeCountOfRow 9881527843552324 6234549927241963
    (28*10^18) 95 127000000000000000 k d (by decide)
    (by decide +kernel) (by decide +kernel) hgap
  norm_num at hsmall ⊢
  exact hsmall

theorem counterexampleLargeCount
    (hVerified : ∀ a j : ℕ, 2 ≤ a → a ≤ 28*10^18 →
      FirstCrossing a j → orbit a j < a)
    (n k : ℕ) (hn : 2 ≤ n) (hc : FirstCrossing n k) (hnodrop : n ≤ orbit n k)
    (hs : runCount n k ≤ 95)
    (hruns : (n:ℝ)*((k:ℝ)*Real.log 2 - (oddCount n k:ℝ)*Real.log 3) ≤ runCount n k) :
    127000000000000000 < oddCount n k := by
  have hn' : 28*10^18 < n :=
    lt_of_not_ge (fun h => (not_lt_of_ge hnodrop) (hVerified n k hn h hc))
  have hb : (28*10^18:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn'.le
  have hg := firstCrossingLogGap n k hc
  apply logGapLargeCount k (oddCount n k) hg
  exact (mul_le_mul_of_nonneg_right hb hg.le).trans
    (hruns.trans (by exact_mod_cast hs))

theorem seedAfterRecord {n k : Nat} (published : PublishedSeedRange)
    (record : PublishedRecordBound) (data : FailureData n k)
    (hn : 2 ≤ n) (cross : FirstCrossing n k) (fail : n ≤ orbit n k)
    (runs : runCount n k ≤ 95) :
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
    (count : data.starts.length ≤ 95) (fpos : 0 < F) (hpos : 0 < H)
    (lower : ∀ x ∈ data.starts, F ≤ x)
    (few : (data.starts.filter (belowHeight H)).length ≤ r) :
    (recordSeed:ℝ)*logGap k (oddCount n k) <
      (r:ℝ)*((recordSeed:ℝ)/F) + 95*((recordSeed:ℝ)/((2^H-1:Nat):ℝ)) := by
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

theorem initiallyBelow {n k H : Nat} (data : FailureData n k)
    (many : 0 < (data.starts.filter (belowHeight H)).length) :
    n+1 < 2^H := by
  cases listEq : data.starts.filter (belowHeight H) with
  | nil => simp [listEq] at many
  | cons x xs =>
    have inFilter : x ∈ data.starts.filter (belowHeight H) := by simp [listEq]
    obtain ⟨hx, pred⟩ := List.mem_filter.mp inFilter
    have hsmall : x+1 < 2^H := of_decide_eq_true pred
    have hLower := (data.startBounds x hx).1
    omega

private theorem restartCap {n final k d H r cap : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (first : n+1 < 2^H)
    (many : r+1 ≤ (starts.filter fun x => decide (x+1 < 2^H)).length)
    (count : starts.length ≤ 95)
    (numeric : (H:ℝ)*(geoReal (317/200) (95-r) + r) < (cap:ℝ)) : d < cap := by
  have h := restartBudget path lower last first many
  have g := geoMono (317/200:ℝ) (by norm_num) (Nat.sub_le_sub_right count r)
  have hr : (d:ℝ) < (cap:ℝ) := lt_of_le_of_lt
    (le_trans h (mul_le_mul_of_nonneg_left
      (add_le_add_left g (r:ℝ)) (by positivity))) numeric
  exact_mod_cast hr

theorem logGapRow2 (k d : ℕ) (hd : d < 205632218873398596256)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (8020:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 123139092617126647266 77692117359936589403
    202780263237295321099 127940101513462006853
    (1000*recordSeed) 8020 k d (by decide) (by decide) (by decide)
    (by omega) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow1 (k d : ℕ) (hd : d < 18000000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (9:ℝ) < 10000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 49373105075258054570781 31150961018190238869556
    2727782575569043909543559 1721039188200292347893905
    (10000*recordSeed) 9 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow3 (k d : ℕ) (hd : d < 54000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (23800:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 43497921996957973433 27444133206411171953
    79641170620168673833 50247984153525417450
    (1000*recordSeed) 23800 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow4 (k d : ℕ) (hd : d < 1400000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (357000:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 630118245525664765 397560349370386783
    6724555128221608268 4242721909926539673
    (1000*recordSeed) 357000 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

def Target95 : Prop :=
  ∀ n k : Nat, 2 ≤ n → FirstCrossing n k → runCount n k ≤ 95 → orbit n k < n

theorem fromControl (ctrl : Control 88 95 (205632218873398596256-1))
    (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target95 := by
  intro n k hn cross countRuns
  by_contra! fail
  obtain ⟨data⟩ := getFailureData hn cross fail
  have bigger := seedAfterRecord seedRange record data hn cross fail countRuns
  have lowerN : 2000 ≤ n := by unfold recordSeed at bigger; omega
  have lower : ∀ x ∈ data.starts, 2000 ≤ x :=
    fun x hx => lowerN.trans (data.startBounds x hx).1
  have last := lowerN.trans fail
  have count : data.starts.length ≤ 95 := by rw [← data.count]; exact countRuns
  have npos : 0 < n := by omega
  have realCount : (runCount n k:ℝ) ≤ 95 := by exact_mod_cast countRuns
  have product := runProductBound data npos fail
  have product95 : (n:ℝ)*logGap k (oddCount n k) ≤ 95 := product.le.trans realCount
  have gapPos : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  have Hnon : 0 ≤ height n := by
    unfold height
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) logTwoHalf)
  have budget := segmentBudget data.blocks logTwoHalf logThreeRatio lower last
  have geo := geoMono (317/200:ℝ) (by norm_num) count
  have height95 : (oddCount n k:ℝ) ≤ height n * geoReal (317/200) 95 :=
    budget.trans (mul_le_mul_of_nonneg_left geo Hnon)
  have cap1 := crossingCutoff95 rhin n k (by omega) cross product95 height95
  have row1 := logGapRow1 k (oddCount n k) cap1 gapPos

  change (9:ℝ) < 10000*(recordSeed:ℝ)*logGap k (oddCount n k) at row1
  have recordLower : ∀ x ∈ data.starts, recordSeed ≤ x := by
    intro x hx
    exact bigger.le.trans (data.startBounds x hx).1
  have recordPos : 0 < recordSeed := by decide +kernel

  have crowd1 : 1 ≤ (data.starts.filter (belowHeight 88)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 88) (F := recordSeed) (r := 0)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (0:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        95*((recordSeed:ℝ)/((2^88-1:Nat):ℝ)) < 9/10000 := by norm_num [recordSeed]
    linarith only [row1, bd, num]
  have first88 := initiallyBelow (H := 88) data crowd1
  have cap2 : oddCount n k < 205632218873398596256 := by
    have d := ctrl data.blocks lower last first88 count
    omega
  have row2 := logGapRow2 k (oddCount n k) cap2 gapPos
  change (8020:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row2

  have crowd2 : 8 ≤ (data.starts.filter (belowHeight 78)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 78) (F := recordSeed) (r := 7)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (7:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        95*((recordSeed:ℝ)/((2^78-1:Nat):ℝ)) < 802/100 := by norm_num [recordSeed]
    linarith only [row2, bd, num]
  have first78 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 78)).length)
  have cap3 : oddCount n k < 54000000000000000000 := by
    apply restartCap (H := 78) (r := 7) data.blocks lower last first78 crowd2 count
    norm_num [geoReal]
  have row3 := logGapRow3 k (oddCount n k) cap3 gapPos
  change (23800:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row3
  have crowd3 : 16 ≤ (data.starts.filter (belowHeight 76)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 76) (F := recordSeed) (r := 15)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (15:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        95*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) < 238/10 := by norm_num [recordSeed]
    linarith only [row3, bd, num]

  have first76 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 76)).length)
  have cap4 : oddCount n k < 1400000000000000000 := by
    apply restartCap (H := 76) (r := 15) data.blocks lower last first76 crowd3 count
    norm_num [geoReal]
  have row4 := logGapRow4 k (oddCount n k) cap4 gapPos
  change (357000:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row4
  have scaledSmall : (recordSeed:ℝ)*logGap k (oddCount n k) < 95 := by
    have ord : (recordSeed:ℝ) ≤ n := by exact_mod_cast bigger.le
    have weak := mul_le_mul_of_nonneg_right ord gapPos.le
    exact (lt_of_le_of_lt weak product).trans_le realCount
  linarith only [row4, scaledSmall]

/- The five bands are subdivided so each proof only reduces a small
number of rows. No native decision procedure is used. -/
private theorem b88_1 : Band 88 1 17 := checked (by decide +kernel)
private theorem b88_17 : Band 88 17 33 := checked (by decide +kernel)
private theorem b88_33 : Band 88 33 49 := checked (by decide +kernel)
private theorem b88_49 : Band 88 49 65 := checked (by decide +kernel)
private theorem b88_65 : Band 88 65 81 := checked (by decide +kernel)
private theorem b88_81 : Band 88 81 88 := checked (by decide +kernel)
theorem check88 : Band 88 1 88 :=
  (join (join (join b88_1 b88_17) (join b88_33 b88_49)) (join b88_65 b88_81))

private theorem b152_1 : Band 152 1 17 := checked (by decide +kernel)
private theorem b152_17 : Band 152 17 33 := checked (by decide +kernel)
private theorem b152_33 : Band 152 33 49 := checked (by decide +kernel)
private theorem b152_49 : Band 152 49 65 := checked (by decide +kernel)
private theorem b152_65 : Band 152 65 81 := checked (by decide +kernel)
private theorem b152_81 : Band 152 81 97 := checked (by decide +kernel)
private theorem b152_97 : Band 152 97 113 := checked (by decide +kernel)
private theorem b152_113 : Band 152 113 129 := checked (by decide +kernel)
private theorem b152_129 : Band 152 129 145 := checked (by decide +kernel)
private theorem b152_145 : Band 152 145 152 := checked (by decide +kernel)
theorem check152 : Band 152 1 152 :=
  (join (join (join (join b152_1 b152_17) (join b152_33 b152_49)) (join (join b152_65 b152_81) (join b152_97 b152_113))) (join b152_129 b152_145))

private theorem b253_1 : Band 253 1 17 := checked (by decide +kernel)
private theorem b253_17 : Band 253 17 33 := checked (by decide +kernel)
private theorem b253_33 : Band 253 33 49 := checked (by decide +kernel)
private theorem b253_49 : Band 253 49 65 := checked (by decide +kernel)
private theorem b253_65 : Band 253 65 81 := checked (by decide +kernel)
private theorem b253_81 : Band 253 81 97 := checked (by decide +kernel)
private theorem b253_97 : Band 253 97 113 := checked (by decide +kernel)
private theorem b253_113 : Band 253 113 129 := checked (by decide +kernel)
private theorem b253_129 : Band 253 129 145 := checked (by decide +kernel)
private theorem b253_145 : Band 253 145 161 := checked (by decide +kernel)
private theorem b253_161 : Band 253 161 177 := checked (by decide +kernel)
private theorem b253_177 : Band 253 177 193 := checked (by decide +kernel)
private theorem b253_193 : Band 253 193 209 := checked (by decide +kernel)
private theorem b253_209 : Band 253 209 225 := checked (by decide +kernel)
private theorem b253_225 : Band 253 225 241 := checked (by decide +kernel)
private theorem b253_241 : Band 253 241 253 := checked (by decide +kernel)
theorem check253 : Band 253 1 253 :=
  (join (join (join (join b253_1 b253_17) (join b253_33 b253_49)) (join (join b253_65 b253_81) (join b253_97 b253_113))) (join (join (join b253_129 b253_145) (join b253_161 b253_177)) (join (join b253_193 b253_209) (join b253_225 b253_241))))

private theorem b413_1 : Band 413 1 17 := checked (by decide +kernel)
private theorem b413_17 : Band 413 17 33 := checked (by decide +kernel)
private theorem b413_33 : Band 413 33 49 := checked (by decide +kernel)
private theorem b413_49 : Band 413 49 65 := checked (by decide +kernel)
private theorem b413_65 : Band 413 65 81 := checked (by decide +kernel)
private theorem b413_81 : Band 413 81 97 := checked (by decide +kernel)
private theorem b413_97 : Band 413 97 113 := checked (by decide +kernel)
private theorem b413_113 : Band 413 113 129 := checked (by decide +kernel)
private theorem b413_129 : Band 413 129 145 := checked (by decide +kernel)
private theorem b413_145 : Band 413 145 161 := checked (by decide +kernel)
private theorem b413_161 : Band 413 161 177 := checked (by decide +kernel)
private theorem b413_177 : Band 413 177 193 := checked (by decide +kernel)
private theorem b413_193 : Band 413 193 209 := checked (by decide +kernel)
private theorem b413_209 : Band 413 209 225 := checked (by decide +kernel)
private theorem b413_225 : Band 413 225 241 := checked (by decide +kernel)
private theorem b413_241 : Band 413 241 257 := checked (by decide +kernel)
private theorem b413_257 : Band 413 257 273 := checked (by decide +kernel)
private theorem b413_273 : Band 413 273 289 := checked (by decide +kernel)
private theorem b413_289 : Band 413 289 305 := checked (by decide +kernel)
private theorem b413_305 : Band 413 305 321 := checked (by decide +kernel)
private theorem b413_321 : Band 413 321 337 := checked (by decide +kernel)
private theorem b413_337 : Band 413 337 353 := checked (by decide +kernel)
private theorem b413_353 : Band 413 353 369 := checked (by decide +kernel)
private theorem b413_369 : Band 413 369 385 := checked (by decide +kernel)
private theorem b413_385 : Band 413 385 401 := checked (by decide +kernel)
private theorem b413_401 : Band 413 401 413 := checked (by decide +kernel)
theorem check413 : Band 413 1 413 :=
  (join (join (join (join (join b413_1 b413_17) (join b413_33 b413_49)) (join (join b413_65 b413_81) (join b413_97 b413_113))) (join (join (join b413_129 b413_145) (join b413_161 b413_177)) (join (join b413_193 b413_209) (join b413_225 b413_241)))) (join (join (join (join b413_257 b413_273) (join b413_289 b413_305)) (join (join b413_321 b413_337) (join b413_353 b413_369))) (join b413_385 b413_401)))

private theorem b667_1 : Band 667 1 17 := checked (by decide +kernel)
private theorem b667_17 : Band 667 17 33 := checked (by decide +kernel)
private theorem b667_33 : Band 667 33 49 := checked (by decide +kernel)
private theorem b667_49 : Band 667 49 65 := checked (by decide +kernel)
private theorem b667_65 : Band 667 65 81 := checked (by decide +kernel)
private theorem b667_81 : Band 667 81 97 := checked (by decide +kernel)
private theorem b667_97 : Band 667 97 113 := checked (by decide +kernel)
private theorem b667_113 : Band 667 113 129 := checked (by decide +kernel)
private theorem b667_129 : Band 667 129 145 := checked (by decide +kernel)
private theorem b667_145 : Band 667 145 161 := checked (by decide +kernel)
private theorem b667_161 : Band 667 161 177 := checked (by decide +kernel)
private theorem b667_177 : Band 667 177 193 := checked (by decide +kernel)
private theorem b667_193 : Band 667 193 209 := checked (by decide +kernel)
private theorem b667_209 : Band 667 209 225 := checked (by decide +kernel)
private theorem b667_225 : Band 667 225 241 := checked (by decide +kernel)
private theorem b667_241 : Band 667 241 257 := checked (by decide +kernel)
private theorem b667_257 : Band 667 257 273 := checked (by decide +kernel)
private theorem b667_273 : Band 667 273 289 := checked (by decide +kernel)
private theorem b667_289 : Band 667 289 305 := checked (by decide +kernel)
private theorem b667_305 : Band 667 305 321 := checked (by decide +kernel)
private theorem b667_321 : Band 667 321 337 := checked (by decide +kernel)
private theorem b667_337 : Band 667 337 353 := checked (by decide +kernel)
private theorem b667_353 : Band 667 353 369 := checked (by decide +kernel)
private theorem b667_369 : Band 667 369 385 := checked (by decide +kernel)
private theorem b667_385 : Band 667 385 401 := checked (by decide +kernel)
private theorem b667_401 : Band 667 401 417 := checked (by decide +kernel)
private theorem b667_417 : Band 667 417 433 := checked (by decide +kernel)
private theorem b667_433 : Band 667 433 449 := checked (by decide +kernel)
private theorem b667_449 : Band 667 449 465 := checked (by decide +kernel)
private theorem b667_465 : Band 667 465 481 := checked (by decide +kernel)
private theorem b667_481 : Band 667 481 497 := checked (by decide +kernel)
private theorem b667_497 : Band 667 497 513 := checked (by decide +kernel)
private theorem b667_513 : Band 667 513 529 := checked (by decide +kernel)
private theorem b667_529 : Band 667 529 545 := checked (by decide +kernel)
private theorem b667_545 : Band 667 545 561 := checked (by decide +kernel)
private theorem b667_561 : Band 667 561 577 := checked (by decide +kernel)
private theorem b667_577 : Band 667 577 593 := checked (by decide +kernel)
private theorem b667_593 : Band 667 593 609 := checked (by decide +kernel)
private theorem b667_609 : Band 667 609 625 := checked (by decide +kernel)
private theorem b667_625 : Band 667 625 641 := checked (by decide +kernel)
private theorem b667_641 : Band 667 641 657 := checked (by decide +kernel)
private theorem b667_657 : Band 667 657 667 := checked (by decide +kernel)
theorem check667 : Band 667 1 667 :=
  (join (join (join (join (join (join b667_1 b667_17) (join b667_33 b667_49)) (join (join b667_65 b667_81) (join b667_97 b667_113))) (join (join (join b667_129 b667_145) (join b667_161 b667_177)) (join (join b667_193 b667_209) (join b667_225 b667_241)))) (join (join (join (join b667_257 b667_273) (join b667_289 b667_305)) (join (join b667_321 b667_337) (join b667_353 b667_369))) (join (join (join b667_385 b667_401) (join b667_417 b667_433)) (join (join b667_449 b667_465) (join b667_481 b667_497))))) (join (join (join (join b667_513 b667_529) (join b667_545 b667_561)) (join (join b667_577 b667_593) (join b667_609 b667_625))) (join b667_641 b667_657)))

/-- Direct exclusion of a first-crossing failure through 95 maximal odd-input
runs. The three external hypotheses appear in the theorem statement. -/
theorem terras95 (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target95 :=
  fromControl (initialControl check88 check152 check253 check413 check667) seedRange record rhin

#print axioms terras95
end Terras93.Case95
