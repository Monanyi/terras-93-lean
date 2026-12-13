import Terras93.SetupBounds
import Terras93.RestartBudget
import Terras93.Rhin
import Terras93.SearchCoverage

/-! Kernel-only two-rise certificate. Extended from Terras93's arithmetic,
inspired by Justin Alick's two-rise chain for m-cycles. The calculation
is for finite first coefficient crossings, including nonperiodic paths.
The final theorem only assumes the three named published bounds. -/
namespace Terras93.Case96
open AuditLocal

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def maxU (H a : Nat) := 2^(H-a)-1
def gate (H a b : Nat) : Bool :=
  decide (2^b * (2^(H+21+(17*b)/10-a)-1) ≤ 3^a * maxU H a - 1)

/-- The inverse is just a candidate. Every active pair explicitly
checks it modulo the required power of two before using it. -/
def inv (a : Nat) : Nat :=
  let A := 3^a
  let m := 2^2048
  let rec go : Nat → Nat
    | 0 => 1
    | n+1 =>
      let y := go n
      y * (m + 2 - A*y % m) % m
  go 11

def test (H a b : Nat) : Bool :=
  let m := 2^(b+(H+21+(17*b)/10-a))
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
    a+c ≤ H+20+(17*b)/10 := by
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
  by_cases h : H+21+(17*b)/10 ≤ a+c
  · have hd : 2^(b+(H+21+(17*b)/10-a)) ∣ 3^a * u + (2^b - 1) := by
      rw [eq]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b+(H+21+(17*b)/10-a) ≤ b+c))
        (Nat.dvd_mul_right _ _)
    have hp' : 0 < 3^a * u + (2^b - 1) := by
      rw [eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hv
    have hm := Nat.le_of_dvd hp' hd
    have active : ∀ j, j ≤ b → gate H a j = true := by
      intro j hj
      unfold gate
      apply decide_eq_true
      have pow2 : 2^(H+21+(17*j)/10-a) ≤ 2^(H+21+(17*b)/10-a) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      apply Nat.le_trans (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hj)
        (Nat.sub_le_sub_right pow2 1))
      have hm' := Nat.mul_le_mul_left (3^a) hM
      have jpos : 0 < 2^b := Nat.pow_pos (by decide)
      rw [Nat.mul_sub, Nat.mul_one, ← Nat.pow_add]
      omega
    have ok := allOK a ha ha'
    unfold good at ok
    have B := prefixChecks_sound active hb (by omega) ok
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at B
    have hsmall : u < 2^(b+(H+21+(17*b)/10-a)) := Nat.lt_of_lt_of_le hu'
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := recover hu hsmall B.1 hd
    omega
  · omega

end Terras93.Case96

namespace Terras93.Case96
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
    (bound : Control J s D) : Control H (s+2) (3*H+D) := by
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
      have raw := heightStepPlain lower2 hb ho1 he1
      have pairN : 10*(a+c) ≤ 10*(H+20)+17*b := by omega
      have pairR : 10*((a:ℝ)+c) ≤ 10*((H:ℝ)+20)+17*b := by exact_mod_cast pairN
      have H2 := heightEvenOddBundle logTwoHalf logThreeRatio lower2 ho1 he1
      have H3 := heightEvenOddBundle logTwoHalf logThreeRatio lower3 ho2 he2
      have bR : (1:ℝ) ≤ b := by exact_mod_cast hb
      have fR : (1:ℝ) ≤ f := by exact_mod_cast hf
      have nh : height x3 < J := by linarith only [H1,H2,H3,pairR,bR,fR,growth]
      have crudeR : (a:ℝ)+c ≤ 3*H := by
        linarith only [H1, raw, oddRunHeight ho1, oddRunHeight ho2,
          Nat.cast_nonneg (α := ℝ) H]
      have crude : a+c ≤ 3*H := by exact_mod_cast crudeR
      simp only [List.length_cons] at count
      have bd := bound p2 all2 last (heightConverse nh) (by omega)
      omega

theorem tailControl : Control 1707 84 (205632218873398596256-7927) := by
  intro n final k d starts path lower last small count
  have bd := segmentBudget path logTwoHalf logThreeRatio lower last
  have gg := geoMono (317/200:ℝ) (by norm_num) count
  have gn := geoNonneg (317/200:ℝ) (by norm_num) starts.length
  have prod := mul_le_mul_of_nonneg_right (heightSmall small).le gn
  have gprod := mul_le_mul_of_nonneg_left gg (show (0:ℝ)≤1707 by norm_num)
  have num : (1707:ℝ)*geoReal (317/200) 84 < 205632218873398596256-7926 := by
    norm_num [geoReal]
  norm_num at prod
  have x : (d:ℝ) < 205632218873398588330 := by
    linarith only [bd,prod,gprod,num]
  have d' : d < 205632218873398588330 := by exact_mod_cast x
  omega

theorem initialControl (h1 : Band 88 1 88) (h2 : Band 152 1 152)
    (h3 : Band 253 1 253) (h4 : Band 413 1 413) (h5 : Band 667 1 667)
    (h6 : Band 1069 1 1069) :
    Control 88 96 (205632218873398596256-1) :=
  peel h1 (J := 152) (by norm_num) (
    peel h2 (J := 253) (by norm_num) (
      peel h3 (J := 413) (by norm_num) (
        peel h4 (J := 667) (by norm_num) (
          peel h5 (J := 1069) (by norm_num) (
            peel h6 (J := 1707) (by norm_num) tailControl)))))

theorem geo96Bound :
    geoReal (317/200:ℝ) 96 ≤ 27270000000000000000 := by
  have h := geoRealClosed (317/200:ℝ) 96
  have hnum : (317/200:ℝ)^96 - 1 ≤ (317/200-1)*27270000000000000000 := by norm_num
  linarith only [h, hnum]

private theorem rhinHeightBound (n k j : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkcap : k < 2^(j+2))
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 96/(n:ℝ)) :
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
per dyadic band, starting already below 2^75. -/
theorem rhinDyadicTail (j : ℕ) (hj : 75 ≤ j) :
    27270000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) < (2:ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, show (75:ℝ) ≤ j by exact_mod_cast hj]

/-- Rhin's bound is an explicit premise; the induction on dyadic bands,
the 96-run geometric sum and the last numerical cutoff are proved here. -/
theorem rhinCutoff96 (n k d : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ 2*d)
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 96/(n:ℝ))
    (hheight : (d:ℝ) ≤ geoReal (317/200:ℝ) 96 *
      (Real.log ((n:ℝ)+1) / Real.log 2)) :
    d < 30000000000000000000000 := by
  let j := d.log2
  have hd : d ≠ 0 := by omega
  have hlo : 2^j ≤ d := Nat.log2_self_le hd
  have hhi : d < 2^(j+1) := Nat.lt_log2_self
  have hkcap : k < 2^(j+2) := by
    rw [pow_succ]
    omega
  have hlog := rhinHeightBound n k j L hn hk hkcap hrhin hsmall
  have hgeo := geoNonneg (317/200:ℝ) (by norm_num) 96
  have hbound : (d:ℝ) ≤ 27270000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) :=
    hheight.trans ((mul_le_mul_of_nonneg_left hlog.le hgeo).trans
      (mul_le_mul_of_nonneg_right geo96Bound (by positivity)))
  have hlast : j ≤ 74 := by
    by_contra! h
    have hbad := hbound.trans_lt (rhinDyadicTail j (by omega))
    exact (not_lt_of_ge (show (2:ℝ)^j ≤ d by exact_mod_cast hlo)) hbad
  have hcap : (d:ℝ) < 30000000000000000000000 := by
    linarith only [hbound, show (j:ℝ) ≤ 74 by exact_mod_cast hlast]
  exact_mod_cast hcap

private theorem oddCountLength (n k : ℕ) : oddCount n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    omega

theorem crossingCutoff96 (rhin : PublishedRhin) (n k : ℕ)
    (hn : 1 ≤ n) (cross : FirstCrossing n k)
    (hsmall : (n:ℝ)*logGap k (oddCount n k) ≤ 96)
    (hheight : (oddCount n k:ℝ) ≤ height n * geoReal (317/200:ℝ) 96) :
    oddCount n k < 30000000000000000000000 := by
  by_cases hzero : oddCount n k = 0
  · rw [hzero]; decide
  obtain ⟨hk, hkd⟩ := crossingLengthBounds n k cross hzero
  have hr := rhin k (oddCount n k) hk (oddCountLength n k)
  have hg : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  rw [abs_of_pos hg] at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := (le_div_iff₀ hn').mpr ((mul_comm _ _).le.trans hsmall)
  rw [mul_comm] at hheight
  exact rhinCutoff96 n k (oddCount n k) (logGap k (oddCount n k))
    hn (by omega) hkd hr hs hheight

theorem logGapLargeCount (k d : ℕ)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3)
    (hsmall : (28*10^18:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) ≤ 96) :
    127000000000000000 < d := by
  apply logGapLargeCountOfRow 9881527843552324 6234549927241963
    (28*10^18) 96 127000000000000000 k d (by decide)
    (by decide +kernel) (by decide +kernel) hgap
  norm_num at hsmall ⊢
  exact hsmall

theorem counterexampleLargeCount
    (hVerified : ∀ a j : ℕ, 2 ≤ a → a ≤ 28*10^18 →
      FirstCrossing a j → orbit a j < a)
    (n k : ℕ) (hn : 2 ≤ n) (hc : FirstCrossing n k) (hnodrop : n ≤ orbit n k)
    (hs : runCount n k ≤ 96)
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
    (runs : runCount n k ≤ 96) :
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
    (count : data.starts.length ≤ 96) (fpos : 0 < F) (hpos : 0 < H)
    (lower : ∀ x ∈ data.starts, F ≤ x)
    (few : (data.starts.filter (belowHeight H)).length ≤ r) :
    (recordSeed:ℝ)*logGap k (oddCount n k) <
      (r:ℝ)*((recordSeed:ℝ)/F) + 96*((recordSeed:ℝ)/((2^H-1:Nat):ℝ)) := by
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
    (count : starts.length ≤ 96)
    (numeric : (H:ℝ)*(geoReal (317/200) (96-r) + r) < (cap:ℝ)) : d < cap := by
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

theorem logGapRow1 (k d : ℕ) (hd : d < 30000000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (9:ℝ) < 10000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 49373105075258054570781 31150961018190238869556
    2727782575569043909543559 1721039188200292347893905
    (10000*recordSeed) 9 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow3 (k d : ℕ) (hd : d < 58000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (23800:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 43497921996957973433 27444133206411171953
    79641170620168673833 50247984153525417450
    (1000*recordSeed) 23800 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow4 (k d : ℕ) (hd : d < 2100000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (357000:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 630118245525664765 397560349370386783
    6724555128221608268 4242721909926539673
    (1000*recordSeed) 357000 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

def Target96 : Prop :=
  ∀ n k : Nat, 2 ≤ n → FirstCrossing n k → runCount n k ≤ 96 → orbit n k < n

theorem fromControl (ctrl : Control 88 96 (205632218873398596256-1))
    (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target96 := by
  intro n k hn cross countRuns
  by_contra! fail
  obtain ⟨data⟩ := getFailureData hn cross fail
  have bigger := seedAfterRecord seedRange record data hn cross fail countRuns
  have lowerN : 2000 ≤ n := by unfold recordSeed at bigger; omega
  have lower : ∀ x ∈ data.starts, 2000 ≤ x :=
    fun x hx => lowerN.trans (data.startBounds x hx).1
  have last := lowerN.trans fail
  have count : data.starts.length ≤ 96 := by rw [← data.count]; exact countRuns
  have npos : 0 < n := by omega
  have realCount : (runCount n k:ℝ) ≤ 96 := by exact_mod_cast countRuns
  have product := runProductBound data npos fail
  have product96 : (n:ℝ)*logGap k (oddCount n k) ≤ 96 := product.le.trans realCount
  have gapPos : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  have Hnon : 0 ≤ height n := by
    unfold height
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) logTwoHalf)
  have budget := segmentBudget data.blocks logTwoHalf logThreeRatio lower last
  have geo := geoMono (317/200:ℝ) (by norm_num) count
  have height96 : (oddCount n k:ℝ) ≤ height n * geoReal (317/200) 96 :=
    budget.trans (mul_le_mul_of_nonneg_left geo Hnon)
  have cap1 := crossingCutoff96 rhin n k (by omega) cross product96 height96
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
        96*((recordSeed:ℝ)/((2^88-1:Nat):ℝ)) < 9/10000 := by norm_num [recordSeed]
    linarith only [row1, bd, num]
  have first88 := initiallyBelow (H := 88) data crowd1
  have cap2 : oddCount n k < 205632218873398596256 := by
    have d := ctrl data.blocks lower last first88 count
    omega
  have row2 := logGapRow2 k (oddCount n k) cap2 gapPos
  change (8020:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row2

  have crowd2 : 9 ≤ (data.starts.filter (belowHeight 84)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 84) (F := recordSeed) (r := 8)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (8:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        96*((recordSeed:ℝ)/((2^84-1:Nat):ℝ)) < 802/100 := by norm_num [recordSeed]
    linarith only [row2, bd, num]
  have first84 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 84)).length)
  have cap3 : oddCount n k < 58000000000000000000 := by
    apply restartCap (H := 84) (r := 8) data.blocks lower last first84 crowd2 count
    norm_num [geoReal]
  have row3 := logGapRow3 k (oddCount n k) cap3 gapPos
  change (23800:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row3
  have crowd3 : 16 ≤ (data.starts.filter (belowHeight 76)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 76) (F := recordSeed) (r := 15)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (15:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        96*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) < 238/10 := by norm_num [recordSeed]
    linarith only [row3, bd, num]

  have first76 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 76)).length)
  have cap4 : oddCount n k < 2100000000000000000 := by
    apply restartCap (H := 76) (r := 15) data.blocks lower last first76 crowd3 count
    norm_num [geoReal]
  have row4 := logGapRow4 k (oddCount n k) cap4 gapPos
  change (357000:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row4
  have scaledSmall : (recordSeed:ℝ)*logGap k (oddCount n k) < 96 := by
    have ord : (recordSeed:ℝ) ≤ n := by exact_mod_cast bigger.le
    have weak := mul_le_mul_of_nonneg_right ord gapPos.le
    exact (lt_of_le_of_lt weak product).trans_le realCount
  linarith only [row4, scaledSmall]

/- The six bands are subdivided so each proof only reduces a small
number of rows. No native decision procedure is used. -/
private theorem b88_1 : Band 88 1 13 := checked (by decide +kernel)
private theorem b88_13 : Band 88 13 25 := checked (by decide +kernel)
private theorem b88_25 : Band 88 25 37 := checked (by decide +kernel)
private theorem b88_37 : Band 88 37 49 := checked (by decide +kernel)
private theorem b88_49 : Band 88 49 61 := checked (by decide +kernel)
private theorem b88_61 : Band 88 61 73 := checked (by decide +kernel)
private theorem b88_73 : Band 88 73 85 := checked (by decide +kernel)
private theorem b88_85 : Band 88 85 88 := checked (by decide +kernel)
theorem check88 : Band 88 1 88 :=
  (join (join (join b88_1 b88_13) (join b88_25 b88_37)) (join (join b88_49 b88_61) (join b88_73 b88_85)))

private theorem b152_1 : Band 152 1 13 := checked (by decide +kernel)
private theorem b152_13 : Band 152 13 25 := checked (by decide +kernel)
private theorem b152_25 : Band 152 25 37 := checked (by decide +kernel)
private theorem b152_37 : Band 152 37 49 := checked (by decide +kernel)
private theorem b152_49 : Band 152 49 61 := checked (by decide +kernel)
private theorem b152_61 : Band 152 61 73 := checked (by decide +kernel)
private theorem b152_73 : Band 152 73 85 := checked (by decide +kernel)
private theorem b152_85 : Band 152 85 97 := checked (by decide +kernel)
private theorem b152_97 : Band 152 97 109 := checked (by decide +kernel)
private theorem b152_109 : Band 152 109 121 := checked (by decide +kernel)
private theorem b152_121 : Band 152 121 133 := checked (by decide +kernel)
private theorem b152_133 : Band 152 133 145 := checked (by decide +kernel)
private theorem b152_145 : Band 152 145 152 := checked (by decide +kernel)
theorem check152 : Band 152 1 152 :=
  (join (join (join (join b152_1 b152_13) (join b152_25 b152_37)) (join (join b152_49 b152_61) (join b152_73 b152_85))) (join (join (join b152_97 b152_109) (join b152_121 b152_133)) b152_145))

private theorem b253_1 : Band 253 1 13 := checked (by decide +kernel)
private theorem b253_13 : Band 253 13 25 := checked (by decide +kernel)
private theorem b253_25 : Band 253 25 37 := checked (by decide +kernel)
private theorem b253_37 : Band 253 37 49 := checked (by decide +kernel)
private theorem b253_49 : Band 253 49 61 := checked (by decide +kernel)
private theorem b253_61 : Band 253 61 73 := checked (by decide +kernel)
private theorem b253_73 : Band 253 73 85 := checked (by decide +kernel)
private theorem b253_85 : Band 253 85 97 := checked (by decide +kernel)
private theorem b253_97 : Band 253 97 109 := checked (by decide +kernel)
private theorem b253_109 : Band 253 109 121 := checked (by decide +kernel)
private theorem b253_121 : Band 253 121 133 := checked (by decide +kernel)
private theorem b253_133 : Band 253 133 145 := checked (by decide +kernel)
private theorem b253_145 : Band 253 145 157 := checked (by decide +kernel)
private theorem b253_157 : Band 253 157 169 := checked (by decide +kernel)
private theorem b253_169 : Band 253 169 181 := checked (by decide +kernel)
private theorem b253_181 : Band 253 181 193 := checked (by decide +kernel)
private theorem b253_193 : Band 253 193 205 := checked (by decide +kernel)
private theorem b253_205 : Band 253 205 217 := checked (by decide +kernel)
private theorem b253_217 : Band 253 217 229 := checked (by decide +kernel)
private theorem b253_229 : Band 253 229 241 := checked (by decide +kernel)
private theorem b253_241 : Band 253 241 253 := checked (by decide +kernel)
theorem check253 : Band 253 1 253 :=
  (join (join (join (join (join b253_1 b253_13) (join b253_25 b253_37)) (join (join b253_49 b253_61) (join b253_73 b253_85))) (join (join (join b253_97 b253_109) (join b253_121 b253_133)) (join (join b253_145 b253_157) (join b253_169 b253_181)))) (join (join (join b253_193 b253_205) (join b253_217 b253_229)) b253_241))

private theorem b413_1 : Band 413 1 13 := checked (by decide +kernel)
private theorem b413_13 : Band 413 13 25 := checked (by decide +kernel)
private theorem b413_25 : Band 413 25 37 := checked (by decide +kernel)
private theorem b413_37 : Band 413 37 49 := checked (by decide +kernel)
private theorem b413_49 : Band 413 49 61 := checked (by decide +kernel)
private theorem b413_61 : Band 413 61 73 := checked (by decide +kernel)
private theorem b413_73 : Band 413 73 85 := checked (by decide +kernel)
private theorem b413_85 : Band 413 85 97 := checked (by decide +kernel)
private theorem b413_97 : Band 413 97 109 := checked (by decide +kernel)
private theorem b413_109 : Band 413 109 121 := checked (by decide +kernel)
private theorem b413_121 : Band 413 121 133 := checked (by decide +kernel)
private theorem b413_133 : Band 413 133 145 := checked (by decide +kernel)
private theorem b413_145 : Band 413 145 157 := checked (by decide +kernel)
private theorem b413_157 : Band 413 157 169 := checked (by decide +kernel)
private theorem b413_169 : Band 413 169 181 := checked (by decide +kernel)
private theorem b413_181 : Band 413 181 193 := checked (by decide +kernel)
private theorem b413_193 : Band 413 193 205 := checked (by decide +kernel)
private theorem b413_205 : Band 413 205 217 := checked (by decide +kernel)
private theorem b413_217 : Band 413 217 229 := checked (by decide +kernel)
private theorem b413_229 : Band 413 229 241 := checked (by decide +kernel)
private theorem b413_241 : Band 413 241 253 := checked (by decide +kernel)
private theorem b413_253 : Band 413 253 265 := checked (by decide +kernel)
private theorem b413_265 : Band 413 265 277 := checked (by decide +kernel)
private theorem b413_277 : Band 413 277 289 := checked (by decide +kernel)
private theorem b413_289 : Band 413 289 301 := checked (by decide +kernel)
private theorem b413_301 : Band 413 301 313 := checked (by decide +kernel)
private theorem b413_313 : Band 413 313 325 := checked (by decide +kernel)
private theorem b413_325 : Band 413 325 337 := checked (by decide +kernel)
private theorem b413_337 : Band 413 337 349 := checked (by decide +kernel)
private theorem b413_349 : Band 413 349 361 := checked (by decide +kernel)
private theorem b413_361 : Band 413 361 373 := checked (by decide +kernel)
private theorem b413_373 : Band 413 373 385 := checked (by decide +kernel)
private theorem b413_385 : Band 413 385 397 := checked (by decide +kernel)
private theorem b413_397 : Band 413 397 409 := checked (by decide +kernel)
private theorem b413_409 : Band 413 409 413 := checked (by decide +kernel)
theorem check413 : Band 413 1 413 :=
  (join (join (join (join (join (join b413_1 b413_13) (join b413_25 b413_37)) (join (join b413_49 b413_61) (join b413_73 b413_85))) (join (join (join b413_97 b413_109) (join b413_121 b413_133)) (join (join b413_145 b413_157) (join b413_169 b413_181)))) (join (join (join (join b413_193 b413_205) (join b413_217 b413_229)) (join (join b413_241 b413_253) (join b413_265 b413_277))) (join (join (join b413_289 b413_301) (join b413_313 b413_325)) (join (join b413_337 b413_349) (join b413_361 b413_373))))) (join (join b413_385 b413_397) b413_409))

private theorem b667_1 : Band 667 1 13 := checked (by decide +kernel)
private theorem b667_13 : Band 667 13 25 := checked (by decide +kernel)
private theorem b667_25 : Band 667 25 37 := checked (by decide +kernel)
private theorem b667_37 : Band 667 37 49 := checked (by decide +kernel)
private theorem b667_49 : Band 667 49 61 := checked (by decide +kernel)
private theorem b667_61 : Band 667 61 73 := checked (by decide +kernel)
private theorem b667_73 : Band 667 73 85 := checked (by decide +kernel)
private theorem b667_85 : Band 667 85 97 := checked (by decide +kernel)
private theorem b667_97 : Band 667 97 109 := checked (by decide +kernel)
private theorem b667_109 : Band 667 109 121 := checked (by decide +kernel)
private theorem b667_121 : Band 667 121 133 := checked (by decide +kernel)
private theorem b667_133 : Band 667 133 145 := checked (by decide +kernel)
private theorem b667_145 : Band 667 145 157 := checked (by decide +kernel)
private theorem b667_157 : Band 667 157 169 := checked (by decide +kernel)
private theorem b667_169 : Band 667 169 181 := checked (by decide +kernel)
private theorem b667_181 : Band 667 181 193 := checked (by decide +kernel)
private theorem b667_193 : Band 667 193 205 := checked (by decide +kernel)
private theorem b667_205 : Band 667 205 217 := checked (by decide +kernel)
private theorem b667_217 : Band 667 217 229 := checked (by decide +kernel)
private theorem b667_229 : Band 667 229 241 := checked (by decide +kernel)
private theorem b667_241 : Band 667 241 253 := checked (by decide +kernel)
private theorem b667_253 : Band 667 253 265 := checked (by decide +kernel)
private theorem b667_265 : Band 667 265 277 := checked (by decide +kernel)
private theorem b667_277 : Band 667 277 289 := checked (by decide +kernel)
private theorem b667_289 : Band 667 289 301 := checked (by decide +kernel)
private theorem b667_301 : Band 667 301 313 := checked (by decide +kernel)
private theorem b667_313 : Band 667 313 325 := checked (by decide +kernel)
private theorem b667_325 : Band 667 325 337 := checked (by decide +kernel)
private theorem b667_337 : Band 667 337 349 := checked (by decide +kernel)
private theorem b667_349 : Band 667 349 361 := checked (by decide +kernel)
private theorem b667_361 : Band 667 361 373 := checked (by decide +kernel)
private theorem b667_373 : Band 667 373 385 := checked (by decide +kernel)
private theorem b667_385 : Band 667 385 397 := checked (by decide +kernel)
private theorem b667_397 : Band 667 397 409 := checked (by decide +kernel)
private theorem b667_409 : Band 667 409 421 := checked (by decide +kernel)
private theorem b667_421 : Band 667 421 433 := checked (by decide +kernel)
private theorem b667_433 : Band 667 433 445 := checked (by decide +kernel)
private theorem b667_445 : Band 667 445 457 := checked (by decide +kernel)
private theorem b667_457 : Band 667 457 469 := checked (by decide +kernel)
private theorem b667_469 : Band 667 469 481 := checked (by decide +kernel)
private theorem b667_481 : Band 667 481 493 := checked (by decide +kernel)
private theorem b667_493 : Band 667 493 505 := checked (by decide +kernel)
private theorem b667_505 : Band 667 505 517 := checked (by decide +kernel)
private theorem b667_517 : Band 667 517 529 := checked (by decide +kernel)
private theorem b667_529 : Band 667 529 541 := checked (by decide +kernel)
private theorem b667_541 : Band 667 541 553 := checked (by decide +kernel)
private theorem b667_553 : Band 667 553 565 := checked (by decide +kernel)
private theorem b667_565 : Band 667 565 577 := checked (by decide +kernel)
private theorem b667_577 : Band 667 577 589 := checked (by decide +kernel)
private theorem b667_589 : Band 667 589 601 := checked (by decide +kernel)
private theorem b667_601 : Band 667 601 613 := checked (by decide +kernel)
private theorem b667_613 : Band 667 613 625 := checked (by decide +kernel)
private theorem b667_625 : Band 667 625 637 := checked (by decide +kernel)
private theorem b667_637 : Band 667 637 649 := checked (by decide +kernel)
private theorem b667_649 : Band 667 649 661 := checked (by decide +kernel)
private theorem b667_661 : Band 667 661 667 := checked (by decide +kernel)
theorem check667 : Band 667 1 667 :=
  (join (join (join (join (join (join b667_1 b667_13) (join b667_25 b667_37)) (join (join b667_49 b667_61) (join b667_73 b667_85))) (join (join (join b667_97 b667_109) (join b667_121 b667_133)) (join (join b667_145 b667_157) (join b667_169 b667_181)))) (join (join (join (join b667_193 b667_205) (join b667_217 b667_229)) (join (join b667_241 b667_253) (join b667_265 b667_277))) (join (join (join b667_289 b667_301) (join b667_313 b667_325)) (join (join b667_337 b667_349) (join b667_361 b667_373))))) (join (join (join (join (join b667_385 b667_397) (join b667_409 b667_421)) (join (join b667_433 b667_445) (join b667_457 b667_469))) (join (join (join b667_481 b667_493) (join b667_505 b667_517)) (join (join b667_529 b667_541) (join b667_553 b667_565)))) (join (join (join b667_577 b667_589) (join b667_601 b667_613)) (join (join b667_625 b667_637) (join b667_649 b667_661)))))

private theorem b1069_1 : Band 1069 1 13 := checked (by decide +kernel)
private theorem b1069_13 : Band 1069 13 25 := checked (by decide +kernel)
private theorem b1069_25 : Band 1069 25 37 := checked (by decide +kernel)
private theorem b1069_37 : Band 1069 37 49 := checked (by decide +kernel)
private theorem b1069_49 : Band 1069 49 61 := checked (by decide +kernel)
private theorem b1069_61 : Band 1069 61 73 := checked (by decide +kernel)
private theorem b1069_73 : Band 1069 73 85 := checked (by decide +kernel)
private theorem b1069_85 : Band 1069 85 97 := checked (by decide +kernel)
private theorem b1069_97 : Band 1069 97 109 := checked (by decide +kernel)
private theorem b1069_109 : Band 1069 109 121 := checked (by decide +kernel)
private theorem b1069_121 : Band 1069 121 133 := checked (by decide +kernel)
private theorem b1069_133 : Band 1069 133 145 := checked (by decide +kernel)
private theorem b1069_145 : Band 1069 145 157 := checked (by decide +kernel)
private theorem b1069_157 : Band 1069 157 169 := checked (by decide +kernel)
private theorem b1069_169 : Band 1069 169 181 := checked (by decide +kernel)
private theorem b1069_181 : Band 1069 181 193 := checked (by decide +kernel)
private theorem b1069_193 : Band 1069 193 205 := checked (by decide +kernel)
private theorem b1069_205 : Band 1069 205 217 := checked (by decide +kernel)
private theorem b1069_217 : Band 1069 217 229 := checked (by decide +kernel)
private theorem b1069_229 : Band 1069 229 241 := checked (by decide +kernel)
private theorem b1069_241 : Band 1069 241 253 := checked (by decide +kernel)
private theorem b1069_253 : Band 1069 253 265 := checked (by decide +kernel)
private theorem b1069_265 : Band 1069 265 277 := checked (by decide +kernel)
private theorem b1069_277 : Band 1069 277 289 := checked (by decide +kernel)
private theorem b1069_289 : Band 1069 289 301 := checked (by decide +kernel)
private theorem b1069_301 : Band 1069 301 313 := checked (by decide +kernel)
private theorem b1069_313 : Band 1069 313 325 := checked (by decide +kernel)
private theorem b1069_325 : Band 1069 325 337 := checked (by decide +kernel)
private theorem b1069_337 : Band 1069 337 349 := checked (by decide +kernel)
private theorem b1069_349 : Band 1069 349 361 := checked (by decide +kernel)
private theorem b1069_361 : Band 1069 361 373 := checked (by decide +kernel)
private theorem b1069_373 : Band 1069 373 385 := checked (by decide +kernel)
private theorem b1069_385 : Band 1069 385 397 := checked (by decide +kernel)
private theorem b1069_397 : Band 1069 397 409 := checked (by decide +kernel)
private theorem b1069_409 : Band 1069 409 421 := checked (by decide +kernel)
private theorem b1069_421 : Band 1069 421 433 := checked (by decide +kernel)
private theorem b1069_433 : Band 1069 433 445 := checked (by decide +kernel)
private theorem b1069_445 : Band 1069 445 457 := checked (by decide +kernel)
private theorem b1069_457 : Band 1069 457 469 := checked (by decide +kernel)
private theorem b1069_469 : Band 1069 469 481 := checked (by decide +kernel)
private theorem b1069_481 : Band 1069 481 493 := checked (by decide +kernel)
private theorem b1069_493 : Band 1069 493 505 := checked (by decide +kernel)
private theorem b1069_505 : Band 1069 505 517 := checked (by decide +kernel)
private theorem b1069_517 : Band 1069 517 529 := checked (by decide +kernel)
private theorem b1069_529 : Band 1069 529 541 := checked (by decide +kernel)
private theorem b1069_541 : Band 1069 541 553 := checked (by decide +kernel)
private theorem b1069_553 : Band 1069 553 565 := checked (by decide +kernel)
private theorem b1069_565 : Band 1069 565 577 := checked (by decide +kernel)
private theorem b1069_577 : Band 1069 577 589 := checked (by decide +kernel)
private theorem b1069_589 : Band 1069 589 601 := checked (by decide +kernel)
private theorem b1069_601 : Band 1069 601 613 := checked (by decide +kernel)
private theorem b1069_613 : Band 1069 613 625 := checked (by decide +kernel)
private theorem b1069_625 : Band 1069 625 637 := checked (by decide +kernel)
private theorem b1069_637 : Band 1069 637 649 := checked (by decide +kernel)
private theorem b1069_649 : Band 1069 649 661 := checked (by decide +kernel)
private theorem b1069_661 : Band 1069 661 673 := checked (by decide +kernel)
private theorem b1069_673 : Band 1069 673 685 := checked (by decide +kernel)
private theorem b1069_685 : Band 1069 685 697 := checked (by decide +kernel)
private theorem b1069_697 : Band 1069 697 709 := checked (by decide +kernel)
private theorem b1069_709 : Band 1069 709 721 := checked (by decide +kernel)
private theorem b1069_721 : Band 1069 721 733 := checked (by decide +kernel)
private theorem b1069_733 : Band 1069 733 745 := checked (by decide +kernel)
private theorem b1069_745 : Band 1069 745 757 := checked (by decide +kernel)
private theorem b1069_757 : Band 1069 757 769 := checked (by decide +kernel)
private theorem b1069_769 : Band 1069 769 781 := checked (by decide +kernel)
private theorem b1069_781 : Band 1069 781 793 := checked (by decide +kernel)
private theorem b1069_793 : Band 1069 793 805 := checked (by decide +kernel)
private theorem b1069_805 : Band 1069 805 817 := checked (by decide +kernel)
private theorem b1069_817 : Band 1069 817 829 := checked (by decide +kernel)
private theorem b1069_829 : Band 1069 829 841 := checked (by decide +kernel)
private theorem b1069_841 : Band 1069 841 853 := checked (by decide +kernel)
private theorem b1069_853 : Band 1069 853 865 := checked (by decide +kernel)
private theorem b1069_865 : Band 1069 865 877 := checked (by decide +kernel)
private theorem b1069_877 : Band 1069 877 889 := checked (by decide +kernel)
private theorem b1069_889 : Band 1069 889 901 := checked (by decide +kernel)
private theorem b1069_901 : Band 1069 901 913 := checked (by decide +kernel)
private theorem b1069_913 : Band 1069 913 925 := checked (by decide +kernel)
private theorem b1069_925 : Band 1069 925 937 := checked (by decide +kernel)
private theorem b1069_937 : Band 1069 937 949 := checked (by decide +kernel)
private theorem b1069_949 : Band 1069 949 961 := checked (by decide +kernel)
private theorem b1069_961 : Band 1069 961 973 := checked (by decide +kernel)
private theorem b1069_973 : Band 1069 973 985 := checked (by decide +kernel)
private theorem b1069_985 : Band 1069 985 997 := checked (by decide +kernel)
private theorem b1069_997 : Band 1069 997 1009 := checked (by decide +kernel)
private theorem b1069_1009 : Band 1069 1009 1021 := checked (by decide +kernel)
private theorem b1069_1021 : Band 1069 1021 1033 := checked (by decide +kernel)
private theorem b1069_1033 : Band 1069 1033 1045 := checked (by decide +kernel)
private theorem b1069_1045 : Band 1069 1045 1057 := checked (by decide +kernel)
private theorem b1069_1057 : Band 1069 1057 1069 := checked (by decide +kernel)
theorem check1069 : Band 1069 1 1069 :=
  (join (join (join (join (join (join (join b1069_1 b1069_13) (join b1069_25 b1069_37)) (join (join b1069_49 b1069_61) (join b1069_73 b1069_85))) (join (join (join b1069_97 b1069_109) (join b1069_121 b1069_133)) (join (join b1069_145 b1069_157) (join b1069_169 b1069_181)))) (join (join (join (join b1069_193 b1069_205) (join b1069_217 b1069_229)) (join (join b1069_241 b1069_253) (join b1069_265 b1069_277))) (join (join (join b1069_289 b1069_301) (join b1069_313 b1069_325)) (join (join b1069_337 b1069_349) (join b1069_361 b1069_373))))) (join (join (join (join (join b1069_385 b1069_397) (join b1069_409 b1069_421)) (join (join b1069_433 b1069_445) (join b1069_457 b1069_469))) (join (join (join b1069_481 b1069_493) (join b1069_505 b1069_517)) (join (join b1069_529 b1069_541) (join b1069_553 b1069_565)))) (join (join (join (join b1069_577 b1069_589) (join b1069_601 b1069_613)) (join (join b1069_625 b1069_637) (join b1069_649 b1069_661))) (join (join (join b1069_673 b1069_685) (join b1069_697 b1069_709)) (join (join b1069_721 b1069_733) (join b1069_745 b1069_757)))))) (join (join (join (join (join b1069_769 b1069_781) (join b1069_793 b1069_805)) (join (join b1069_817 b1069_829) (join b1069_841 b1069_853))) (join (join (join b1069_865 b1069_877) (join b1069_889 b1069_901)) (join (join b1069_913 b1069_925) (join b1069_937 b1069_949)))) (join (join (join (join b1069_961 b1069_973) (join b1069_985 b1069_997)) (join (join b1069_1009 b1069_1021) (join b1069_1033 b1069_1045))) b1069_1057)))

/-- Direct exclusion of a first-crossing failure through 96 maximal odd-input
runs. The three external hypotheses appear in the theorem statement. -/
theorem terras96 (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target96 :=
  fromControl (initialControl check88 check152 check253 check413 check667 check1069) seedRange record rhin

#print axioms terras96
end Terras93.Case96
