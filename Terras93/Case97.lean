import Terras93.SetupBounds
import Terras93.RestartBudget
import Terras93.Rhin
import Terras93.SearchCoverage


/-!
Conditional first-crossing theorem through 97 odd-input runs.
This file includes the complete six-band kernel certificate of the
96-run argument, then a separate logarithmic pinning calculation and
four-index verifier. Only explicit published bounds occur as premises.
The final theorem is Terras93.Case97.terras97; see the end for #print axioms.
-/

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

end Terras93.Case96

namespace Terras93.Case97

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def C : Nat := 11235001691093021257301
def D (a c : Nat) := 3^(a+c)
def M (a c : Nat) := 2^a * D a c
def Wnum (a b c f : Nat) :=
   D a c + (2^b-1)*2^a*3^c + (2^f-1)*2^(a+b+c)
def N (a b c f : Nat) := C * Wnum a b c f + D a c

def numB (a : Nat) := min 28 ((585*a-14000)/1000)
def numC (a b : Nat) := 108+17*b/10-a
def numF (a b c : Nat) := min 41 ((585*(a+c)+1-22000-1000*b)/1000)

def check (a b c f : Nat) : Bool :=
  let r := N a b c f % M a c
  decide (6 * D a c ≤ r) && decide (r + 6 * D a c ≤ M a c)

def row (a b c : Nat) : Bool :=
  (List.range' 1 (numF a b c)).all (check a b c)

def good (a b : Nat) : Bool :=
  (List.range' 1 (numC a b)).all (row a b)

def part (a l r : Nat) : Bool :=
  (List.range' l (r-l)).all (good a)

def Part (a l r : Nat) : Prop :=
  ∀ b, l ≤ b → b < r → good a b = true

theorem checked {a l r : Nat} (ok : part a l r = true) : Part a l r := by
  intro b left right
  unfold part at ok
  exact List.all_eq_true.mp ok b (List.mem_range'_1.mpr ⟨left, by omega⟩)

theorem join {a l m r : Nat} (left : Part a l m) (right : Part a m r) :
    Part a l r := by
  intro b h₁ h₂
  by_cases h : b < m
  · exact left b h₁ h
  · exact right b (by omega) h₂

def Table : Prop := ∀ a, 26 ≤ a → a ≤ 73 → Part a 1 (1+numB a)

theorem covered (tab : Table) {a b c f : Nat} (ha : 26 ≤ a) (ha' : a ≤ 73)
    (hb : 1 ≤ b) (hb' : b ≤ 28) (hc : 1 ≤ c)
    (hf : 1 ≤ f) (hf' : f ≤ 41)
    (h1 : 14000+1000*b < 585*a+1)
    (h2 : 22000+1000*(b+f) < 585*(a+c)+2)
    (h3 : a+c ≤ 108+17*b/10) :
    check a b c f = true := by
  have g := tab a ha ha' b hb (by unfold numB; omega)
  unfold good at g
  have r := List.all_eq_true.mp g c (List.mem_range'_1.mpr ⟨hc, by unfold numC; omega⟩)
  unfold row at r
  exact List.all_eq_true.mp r f (List.mem_range'_1.mpr ⟨hf, by unfold numF; omega⟩)

theorem separate {a b c f : Nat} (ok : check a b c f = true) (u : Nat) :
    M a c * u + 6 * D a c ≤ N a b c f ∨
    N a b c f + 6 * D a c ≤ M a c * u := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have decomp := Nat.mod_add_div (N a b c f) (M a c)
  by_cases h : u ≤ N a b c f / M a c
  · left
    have := Nat.mul_le_mul_left (M a c) h
    omega
  · right
    have := Nat.mul_le_mul_left (M a c)
      (show N a b c f / M a c + 1 ≤ u by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega


/-- A natural-valued form of the two height inequalities implies all
the individual search bounds, even without the explicit a,b,f cutoffs. -/
theorem domain {a b c f : Nat}
    (ha' : a < 74) (hb : 1 ≤ b)
    (h1 : 14000+1000*b < 585*a+1)
    (h2 : 22000+1000*(b+f) < 585*(a+c)+2)
    (h3 : a+c ≤ 108+17*b/10) :
    26 ≤ a ∧ a ≤ 73 ∧ b ≤ 28 ∧ f ≤ 41 := by
  omega

theorem impossible (tab : Table) {a b c f n : Nat}
    (ha' : a < 74) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (h1 : 14000+1000*b < 585*a+1)
    (h2 : 22000+1000*(b+f) < 585*(a+c)+2)
    (h3 : a+c ≤ 108+17*b/10)
    (fac : 2^a ∣ n+1)
    (lo : n*D a c < C*Wnum a b c f + 6*D a c)
    (hi : C*Wnum a b c f < n*D a c + 6*D a c) :
    False := by
  obtain ⟨ha,ha2,hb2,hf2⟩ := domain ha' hb h1 h2 h3
  obtain ⟨u,hu⟩ := fac
  have pass := covered tab ha ha2 hb hb2 hc hf hf2 h1 h2 h3
  have eq : M a c * u = n * D a c + D a c := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, hu]
    unfold M
    ac_rfl
  have bad := separate pass u
  rw [eq] at bad
  unfold N at bad
  omega


def Rows (l r : Nat) : Prop :=
  ∀ a, l ≤ a → a < r → Part a 1 (1+numB a)

theorem single {i : Nat} (ok : Part i 1 (1+numB i)) : Rows i (i+1) := by
  intro a h₁ h₂
  rw [show a = i by omega]
  exact ok

theorem joinRows {l m r : Nat} (left : Rows l m) (right : Rows m r) :
    Rows l r := by
  intro a h₁ h₂
  by_cases h : a < m
  · exact left a h₁ h
  · exact right a (by omega) h₂

private theorem p26_1 : Part 26 1 2 := checked (by decide +kernel)
private theorem ra26 : Rows 26 27 :=
  single p26_1

private theorem p27_1 : Part 27 1 2 := checked (by decide +kernel)
private theorem ra27 : Rows 27 28 :=
  single p27_1

private theorem p28_1 : Part 28 1 3 := checked (by decide +kernel)
private theorem ra28 : Rows 28 29 :=
  single p28_1

private theorem p29_1 : Part 29 1 3 := checked (by decide +kernel)
private theorem ra29 : Rows 29 30 :=
  single p29_1

private theorem p30_1 : Part 30 1 4 := checked (by decide +kernel)
private theorem ra30 : Rows 30 31 :=
  single p30_1

private theorem p31_1 : Part 31 1 4 := checked (by decide +kernel)
private theorem p31_4 : Part 31 4 5 := checked (by decide +kernel)
private theorem ra31 : Rows 31 32 :=
  single (join p31_1 p31_4)

private theorem p32_1 : Part 32 1 4 := checked (by decide +kernel)
private theorem p32_4 : Part 32 4 5 := checked (by decide +kernel)
private theorem ra32 : Rows 32 33 :=
  single (join p32_1 p32_4)

private theorem p33_1 : Part 33 1 4 := checked (by decide +kernel)
private theorem p33_4 : Part 33 4 6 := checked (by decide +kernel)
private theorem ra33 : Rows 33 34 :=
  single (join p33_1 p33_4)

private theorem p34_1 : Part 34 1 4 := checked (by decide +kernel)
private theorem p34_4 : Part 34 4 6 := checked (by decide +kernel)
private theorem ra34 : Rows 34 35 :=
  single (join p34_1 p34_4)

private theorem p35_1 : Part 35 1 4 := checked (by decide +kernel)
private theorem p35_4 : Part 35 4 7 := checked (by decide +kernel)
private theorem ra35 : Rows 35 36 :=
  single (join p35_1 p35_4)

private theorem p36_1 : Part 36 1 4 := checked (by decide +kernel)
private theorem p36_4 : Part 36 4 7 := checked (by decide +kernel)
private theorem p36_7 : Part 36 7 8 := checked (by decide +kernel)
private theorem ra36 : Rows 36 37 :=
  single (join (join p36_1 p36_4) p36_7)

private theorem p37_1 : Part 37 1 4 := checked (by decide +kernel)
private theorem p37_4 : Part 37 4 7 := checked (by decide +kernel)
private theorem p37_7 : Part 37 7 8 := checked (by decide +kernel)
private theorem ra37 : Rows 37 38 :=
  single (join (join p37_1 p37_4) p37_7)

private theorem p38_1 : Part 38 1 4 := checked (by decide +kernel)
private theorem p38_4 : Part 38 4 7 := checked (by decide +kernel)
private theorem p38_7 : Part 38 7 9 := checked (by decide +kernel)
private theorem ra38 : Rows 38 39 :=
  single (join (join p38_1 p38_4) p38_7)

private theorem p39_1 : Part 39 1 4 := checked (by decide +kernel)
private theorem p39_4 : Part 39 4 7 := checked (by decide +kernel)
private theorem p39_7 : Part 39 7 9 := checked (by decide +kernel)
private theorem ra39 : Rows 39 40 :=
  single (join (join p39_1 p39_4) p39_7)

private theorem p40_1 : Part 40 1 4 := checked (by decide +kernel)
private theorem p40_4 : Part 40 4 7 := checked (by decide +kernel)
private theorem p40_7 : Part 40 7 10 := checked (by decide +kernel)
private theorem ra40 : Rows 40 41 :=
  single (join (join p40_1 p40_4) p40_7)

private theorem p41_1 : Part 41 1 4 := checked (by decide +kernel)
private theorem p41_4 : Part 41 4 7 := checked (by decide +kernel)
private theorem p41_7 : Part 41 7 10 := checked (by decide +kernel)
private theorem ra41 : Rows 41 42 :=
  single (join (join p41_1 p41_4) p41_7)

private theorem p42_1 : Part 42 1 4 := checked (by decide +kernel)
private theorem p42_4 : Part 42 4 7 := checked (by decide +kernel)
private theorem p42_7 : Part 42 7 10 := checked (by decide +kernel)
private theorem p42_10 : Part 42 10 11 := checked (by decide +kernel)
private theorem ra42 : Rows 42 43 :=
  single (join (join p42_1 p42_4) (join p42_7 p42_10))

private theorem p43_1 : Part 43 1 4 := checked (by decide +kernel)
private theorem p43_4 : Part 43 4 7 := checked (by decide +kernel)
private theorem p43_7 : Part 43 7 10 := checked (by decide +kernel)
private theorem p43_10 : Part 43 10 12 := checked (by decide +kernel)
private theorem ra43 : Rows 43 44 :=
  single (join (join p43_1 p43_4) (join p43_7 p43_10))

private theorem p44_1 : Part 44 1 4 := checked (by decide +kernel)
private theorem p44_4 : Part 44 4 7 := checked (by decide +kernel)
private theorem p44_7 : Part 44 7 10 := checked (by decide +kernel)
private theorem p44_10 : Part 44 10 12 := checked (by decide +kernel)
private theorem ra44 : Rows 44 45 :=
  single (join (join p44_1 p44_4) (join p44_7 p44_10))

private theorem p45_1 : Part 45 1 4 := checked (by decide +kernel)
private theorem p45_4 : Part 45 4 7 := checked (by decide +kernel)
private theorem p45_7 : Part 45 7 10 := checked (by decide +kernel)
private theorem p45_10 : Part 45 10 13 := checked (by decide +kernel)
private theorem ra45 : Rows 45 46 :=
  single (join (join p45_1 p45_4) (join p45_7 p45_10))

private theorem p46_1 : Part 46 1 4 := checked (by decide +kernel)
private theorem p46_4 : Part 46 4 7 := checked (by decide +kernel)
private theorem p46_7 : Part 46 7 10 := checked (by decide +kernel)
private theorem p46_10 : Part 46 10 13 := checked (by decide +kernel)
private theorem ra46 : Rows 46 47 :=
  single (join (join p46_1 p46_4) (join p46_7 p46_10))

private theorem p47_1 : Part 47 1 4 := checked (by decide +kernel)
private theorem p47_4 : Part 47 4 7 := checked (by decide +kernel)
private theorem p47_7 : Part 47 7 10 := checked (by decide +kernel)
private theorem p47_10 : Part 47 10 13 := checked (by decide +kernel)
private theorem p47_13 : Part 47 13 14 := checked (by decide +kernel)
private theorem ra47 : Rows 47 48 :=
  single (join (join (join p47_1 p47_4) (join p47_7 p47_10)) p47_13)

private theorem p48_1 : Part 48 1 4 := checked (by decide +kernel)
private theorem p48_4 : Part 48 4 7 := checked (by decide +kernel)
private theorem p48_7 : Part 48 7 10 := checked (by decide +kernel)
private theorem p48_10 : Part 48 10 13 := checked (by decide +kernel)
private theorem p48_13 : Part 48 13 15 := checked (by decide +kernel)
private theorem ra48 : Rows 48 49 :=
  single (join (join (join p48_1 p48_4) (join p48_7 p48_10)) p48_13)

private theorem p49_1 : Part 49 1 4 := checked (by decide +kernel)
private theorem p49_4 : Part 49 4 7 := checked (by decide +kernel)
private theorem p49_7 : Part 49 7 10 := checked (by decide +kernel)
private theorem p49_10 : Part 49 10 13 := checked (by decide +kernel)
private theorem p49_13 : Part 49 13 15 := checked (by decide +kernel)
private theorem ra49 : Rows 49 50 :=
  single (join (join (join p49_1 p49_4) (join p49_7 p49_10)) p49_13)

private theorem p50_1 : Part 50 1 4 := checked (by decide +kernel)
private theorem p50_4 : Part 50 4 7 := checked (by decide +kernel)
private theorem p50_7 : Part 50 7 10 := checked (by decide +kernel)
private theorem p50_10 : Part 50 10 13 := checked (by decide +kernel)
private theorem p50_13 : Part 50 13 16 := checked (by decide +kernel)
private theorem ra50 : Rows 50 51 :=
  single (join (join (join p50_1 p50_4) (join p50_7 p50_10)) p50_13)

private theorem p51_1 : Part 51 1 4 := checked (by decide +kernel)
private theorem p51_4 : Part 51 4 7 := checked (by decide +kernel)
private theorem p51_7 : Part 51 7 10 := checked (by decide +kernel)
private theorem p51_10 : Part 51 10 13 := checked (by decide +kernel)
private theorem p51_13 : Part 51 13 16 := checked (by decide +kernel)
private theorem ra51 : Rows 51 52 :=
  single (join (join (join p51_1 p51_4) (join p51_7 p51_10)) p51_13)

private theorem p52_1 : Part 52 1 4 := checked (by decide +kernel)
private theorem p52_4 : Part 52 4 7 := checked (by decide +kernel)
private theorem p52_7 : Part 52 7 10 := checked (by decide +kernel)
private theorem p52_10 : Part 52 10 13 := checked (by decide +kernel)
private theorem p52_13 : Part 52 13 16 := checked (by decide +kernel)
private theorem p52_16 : Part 52 16 17 := checked (by decide +kernel)
private theorem ra52 : Rows 52 53 :=
  single (join (join (join p52_1 p52_4) (join p52_7 p52_10)) (join p52_13 p52_16))

private theorem p53_1 : Part 53 1 4 := checked (by decide +kernel)
private theorem p53_4 : Part 53 4 7 := checked (by decide +kernel)
private theorem p53_7 : Part 53 7 10 := checked (by decide +kernel)
private theorem p53_10 : Part 53 10 13 := checked (by decide +kernel)
private theorem p53_13 : Part 53 13 16 := checked (by decide +kernel)
private theorem p53_16 : Part 53 16 18 := checked (by decide +kernel)
private theorem ra53 : Rows 53 54 :=
  single (join (join (join p53_1 p53_4) (join p53_7 p53_10)) (join p53_13 p53_16))

private theorem p54_1 : Part 54 1 4 := checked (by decide +kernel)
private theorem p54_4 : Part 54 4 7 := checked (by decide +kernel)
private theorem p54_7 : Part 54 7 10 := checked (by decide +kernel)
private theorem p54_10 : Part 54 10 13 := checked (by decide +kernel)
private theorem p54_13 : Part 54 13 16 := checked (by decide +kernel)
private theorem p54_16 : Part 54 16 18 := checked (by decide +kernel)
private theorem ra54 : Rows 54 55 :=
  single (join (join (join p54_1 p54_4) (join p54_7 p54_10)) (join p54_13 p54_16))

private theorem p55_1 : Part 55 1 4 := checked (by decide +kernel)
private theorem p55_4 : Part 55 4 7 := checked (by decide +kernel)
private theorem p55_7 : Part 55 7 10 := checked (by decide +kernel)
private theorem p55_10 : Part 55 10 13 := checked (by decide +kernel)
private theorem p55_13 : Part 55 13 16 := checked (by decide +kernel)
private theorem p55_16 : Part 55 16 19 := checked (by decide +kernel)
private theorem ra55 : Rows 55 56 :=
  single (join (join (join p55_1 p55_4) (join p55_7 p55_10)) (join p55_13 p55_16))

private theorem p56_1 : Part 56 1 4 := checked (by decide +kernel)
private theorem p56_4 : Part 56 4 7 := checked (by decide +kernel)
private theorem p56_7 : Part 56 7 10 := checked (by decide +kernel)
private theorem p56_10 : Part 56 10 13 := checked (by decide +kernel)
private theorem p56_13 : Part 56 13 16 := checked (by decide +kernel)
private theorem p56_16 : Part 56 16 19 := checked (by decide +kernel)
private theorem ra56 : Rows 56 57 :=
  single (join (join (join p56_1 p56_4) (join p56_7 p56_10)) (join p56_13 p56_16))

private theorem p57_1 : Part 57 1 4 := checked (by decide +kernel)
private theorem p57_4 : Part 57 4 7 := checked (by decide +kernel)
private theorem p57_7 : Part 57 7 10 := checked (by decide +kernel)
private theorem p57_10 : Part 57 10 13 := checked (by decide +kernel)
private theorem p57_13 : Part 57 13 16 := checked (by decide +kernel)
private theorem p57_16 : Part 57 16 19 := checked (by decide +kernel)
private theorem p57_19 : Part 57 19 20 := checked (by decide +kernel)
private theorem ra57 : Rows 57 58 :=
  single (join (join (join p57_1 p57_4) (join p57_7 p57_10)) (join (join p57_13 p57_16) p57_19))

private theorem p58_1 : Part 58 1 4 := checked (by decide +kernel)
private theorem p58_4 : Part 58 4 7 := checked (by decide +kernel)
private theorem p58_7 : Part 58 7 10 := checked (by decide +kernel)
private theorem p58_10 : Part 58 10 13 := checked (by decide +kernel)
private theorem p58_13 : Part 58 13 16 := checked (by decide +kernel)
private theorem p58_16 : Part 58 16 19 := checked (by decide +kernel)
private theorem p58_19 : Part 58 19 20 := checked (by decide +kernel)
private theorem ra58 : Rows 58 59 :=
  single (join (join (join p58_1 p58_4) (join p58_7 p58_10)) (join (join p58_13 p58_16) p58_19))

private theorem p59_1 : Part 59 1 4 := checked (by decide +kernel)
private theorem p59_4 : Part 59 4 7 := checked (by decide +kernel)
private theorem p59_7 : Part 59 7 10 := checked (by decide +kernel)
private theorem p59_10 : Part 59 10 13 := checked (by decide +kernel)
private theorem p59_13 : Part 59 13 16 := checked (by decide +kernel)
private theorem p59_16 : Part 59 16 19 := checked (by decide +kernel)
private theorem p59_19 : Part 59 19 21 := checked (by decide +kernel)
private theorem ra59 : Rows 59 60 :=
  single (join (join (join p59_1 p59_4) (join p59_7 p59_10)) (join (join p59_13 p59_16) p59_19))

private theorem p60_1 : Part 60 1 4 := checked (by decide +kernel)
private theorem p60_4 : Part 60 4 7 := checked (by decide +kernel)
private theorem p60_7 : Part 60 7 10 := checked (by decide +kernel)
private theorem p60_10 : Part 60 10 13 := checked (by decide +kernel)
private theorem p60_13 : Part 60 13 16 := checked (by decide +kernel)
private theorem p60_16 : Part 60 16 19 := checked (by decide +kernel)
private theorem p60_19 : Part 60 19 22 := checked (by decide +kernel)
private theorem ra60 : Rows 60 61 :=
  single (join (join (join p60_1 p60_4) (join p60_7 p60_10)) (join (join p60_13 p60_16) p60_19))

private theorem p61_1 : Part 61 1 4 := checked (by decide +kernel)
private theorem p61_4 : Part 61 4 7 := checked (by decide +kernel)
private theorem p61_7 : Part 61 7 10 := checked (by decide +kernel)
private theorem p61_10 : Part 61 10 13 := checked (by decide +kernel)
private theorem p61_13 : Part 61 13 16 := checked (by decide +kernel)
private theorem p61_16 : Part 61 16 19 := checked (by decide +kernel)
private theorem p61_19 : Part 61 19 22 := checked (by decide +kernel)
private theorem ra61 : Rows 61 62 :=
  single (join (join (join p61_1 p61_4) (join p61_7 p61_10)) (join (join p61_13 p61_16) p61_19))

private theorem p62_1 : Part 62 1 4 := checked (by decide +kernel)
private theorem p62_4 : Part 62 4 7 := checked (by decide +kernel)
private theorem p62_7 : Part 62 7 10 := checked (by decide +kernel)
private theorem p62_10 : Part 62 10 13 := checked (by decide +kernel)
private theorem p62_13 : Part 62 13 16 := checked (by decide +kernel)
private theorem p62_16 : Part 62 16 19 := checked (by decide +kernel)
private theorem p62_19 : Part 62 19 22 := checked (by decide +kernel)
private theorem p62_22 : Part 62 22 23 := checked (by decide +kernel)
private theorem ra62 : Rows 62 63 :=
  single (join (join (join p62_1 p62_4) (join p62_7 p62_10)) (join (join p62_13 p62_16) (join p62_19 p62_22)))

private theorem p63_1 : Part 63 1 4 := checked (by decide +kernel)
private theorem p63_4 : Part 63 4 7 := checked (by decide +kernel)
private theorem p63_7 : Part 63 7 10 := checked (by decide +kernel)
private theorem p63_10 : Part 63 10 13 := checked (by decide +kernel)
private theorem p63_13 : Part 63 13 16 := checked (by decide +kernel)
private theorem p63_16 : Part 63 16 19 := checked (by decide +kernel)
private theorem p63_19 : Part 63 19 22 := checked (by decide +kernel)
private theorem p63_22 : Part 63 22 23 := checked (by decide +kernel)
private theorem ra63 : Rows 63 64 :=
  single (join (join (join p63_1 p63_4) (join p63_7 p63_10)) (join (join p63_13 p63_16) (join p63_19 p63_22)))

private theorem p64_1 : Part 64 1 4 := checked (by decide +kernel)
private theorem p64_4 : Part 64 4 7 := checked (by decide +kernel)
private theorem p64_7 : Part 64 7 10 := checked (by decide +kernel)
private theorem p64_10 : Part 64 10 13 := checked (by decide +kernel)
private theorem p64_13 : Part 64 13 16 := checked (by decide +kernel)
private theorem p64_16 : Part 64 16 19 := checked (by decide +kernel)
private theorem p64_19 : Part 64 19 22 := checked (by decide +kernel)
private theorem p64_22 : Part 64 22 24 := checked (by decide +kernel)
private theorem ra64 : Rows 64 65 :=
  single (join (join (join p64_1 p64_4) (join p64_7 p64_10)) (join (join p64_13 p64_16) (join p64_19 p64_22)))

private theorem p65_1 : Part 65 1 4 := checked (by decide +kernel)
private theorem p65_4 : Part 65 4 7 := checked (by decide +kernel)
private theorem p65_7 : Part 65 7 10 := checked (by decide +kernel)
private theorem p65_10 : Part 65 10 13 := checked (by decide +kernel)
private theorem p65_13 : Part 65 13 16 := checked (by decide +kernel)
private theorem p65_16 : Part 65 16 19 := checked (by decide +kernel)
private theorem p65_19 : Part 65 19 22 := checked (by decide +kernel)
private theorem p65_22 : Part 65 22 25 := checked (by decide +kernel)
private theorem ra65 : Rows 65 66 :=
  single (join (join (join p65_1 p65_4) (join p65_7 p65_10)) (join (join p65_13 p65_16) (join p65_19 p65_22)))

private theorem p66_1 : Part 66 1 4 := checked (by decide +kernel)
private theorem p66_4 : Part 66 4 7 := checked (by decide +kernel)
private theorem p66_7 : Part 66 7 10 := checked (by decide +kernel)
private theorem p66_10 : Part 66 10 13 := checked (by decide +kernel)
private theorem p66_13 : Part 66 13 16 := checked (by decide +kernel)
private theorem p66_16 : Part 66 16 19 := checked (by decide +kernel)
private theorem p66_19 : Part 66 19 22 := checked (by decide +kernel)
private theorem p66_22 : Part 66 22 25 := checked (by decide +kernel)
private theorem ra66 : Rows 66 67 :=
  single (join (join (join p66_1 p66_4) (join p66_7 p66_10)) (join (join p66_13 p66_16) (join p66_19 p66_22)))

private theorem p67_1 : Part 67 1 4 := checked (by decide +kernel)
private theorem p67_4 : Part 67 4 7 := checked (by decide +kernel)
private theorem p67_7 : Part 67 7 10 := checked (by decide +kernel)
private theorem p67_10 : Part 67 10 13 := checked (by decide +kernel)
private theorem p67_13 : Part 67 13 16 := checked (by decide +kernel)
private theorem p67_16 : Part 67 16 19 := checked (by decide +kernel)
private theorem p67_19 : Part 67 19 22 := checked (by decide +kernel)
private theorem p67_22 : Part 67 22 25 := checked (by decide +kernel)
private theorem p67_25 : Part 67 25 26 := checked (by decide +kernel)
private theorem ra67 : Rows 67 68 :=
  single (join (join (join (join p67_1 p67_4) (join p67_7 p67_10)) (join (join p67_13 p67_16) (join p67_19 p67_22))) p67_25)

private theorem p68_1 : Part 68 1 4 := checked (by decide +kernel)
private theorem p68_4 : Part 68 4 7 := checked (by decide +kernel)
private theorem p68_7 : Part 68 7 10 := checked (by decide +kernel)
private theorem p68_10 : Part 68 10 13 := checked (by decide +kernel)
private theorem p68_13 : Part 68 13 16 := checked (by decide +kernel)
private theorem p68_16 : Part 68 16 19 := checked (by decide +kernel)
private theorem p68_19 : Part 68 19 22 := checked (by decide +kernel)
private theorem p68_22 : Part 68 22 25 := checked (by decide +kernel)
private theorem p68_25 : Part 68 25 26 := checked (by decide +kernel)
private theorem ra68 : Rows 68 69 :=
  single (join (join (join (join p68_1 p68_4) (join p68_7 p68_10)) (join (join p68_13 p68_16) (join p68_19 p68_22))) p68_25)

private theorem p69_1 : Part 69 1 4 := checked (by decide +kernel)
private theorem p69_4 : Part 69 4 7 := checked (by decide +kernel)
private theorem p69_7 : Part 69 7 10 := checked (by decide +kernel)
private theorem p69_10 : Part 69 10 13 := checked (by decide +kernel)
private theorem p69_13 : Part 69 13 16 := checked (by decide +kernel)
private theorem p69_16 : Part 69 16 19 := checked (by decide +kernel)
private theorem p69_19 : Part 69 19 22 := checked (by decide +kernel)
private theorem p69_22 : Part 69 22 25 := checked (by decide +kernel)
private theorem p69_25 : Part 69 25 27 := checked (by decide +kernel)
private theorem ra69 : Rows 69 70 :=
  single (join (join (join (join p69_1 p69_4) (join p69_7 p69_10)) (join (join p69_13 p69_16) (join p69_19 p69_22))) p69_25)

private theorem p70_1 : Part 70 1 4 := checked (by decide +kernel)
private theorem p70_4 : Part 70 4 7 := checked (by decide +kernel)
private theorem p70_7 : Part 70 7 10 := checked (by decide +kernel)
private theorem p70_10 : Part 70 10 13 := checked (by decide +kernel)
private theorem p70_13 : Part 70 13 16 := checked (by decide +kernel)
private theorem p70_16 : Part 70 16 19 := checked (by decide +kernel)
private theorem p70_19 : Part 70 19 22 := checked (by decide +kernel)
private theorem p70_22 : Part 70 22 25 := checked (by decide +kernel)
private theorem p70_25 : Part 70 25 27 := checked (by decide +kernel)
private theorem ra70 : Rows 70 71 :=
  single (join (join (join (join p70_1 p70_4) (join p70_7 p70_10)) (join (join p70_13 p70_16) (join p70_19 p70_22))) p70_25)

private theorem p71_1 : Part 71 1 4 := checked (by decide +kernel)
private theorem p71_4 : Part 71 4 7 := checked (by decide +kernel)
private theorem p71_7 : Part 71 7 10 := checked (by decide +kernel)
private theorem p71_10 : Part 71 10 13 := checked (by decide +kernel)
private theorem p71_13 : Part 71 13 16 := checked (by decide +kernel)
private theorem p71_16 : Part 71 16 19 := checked (by decide +kernel)
private theorem p71_19 : Part 71 19 22 := checked (by decide +kernel)
private theorem p71_22 : Part 71 22 25 := checked (by decide +kernel)
private theorem p71_25 : Part 71 25 28 := checked (by decide +kernel)
private theorem ra71 : Rows 71 72 :=
  single (join (join (join (join p71_1 p71_4) (join p71_7 p71_10)) (join (join p71_13 p71_16) (join p71_19 p71_22))) p71_25)

private theorem p72_1 : Part 72 1 4 := checked (by decide +kernel)
private theorem p72_4 : Part 72 4 7 := checked (by decide +kernel)
private theorem p72_7 : Part 72 7 10 := checked (by decide +kernel)
private theorem p72_10 : Part 72 10 13 := checked (by decide +kernel)
private theorem p72_13 : Part 72 13 16 := checked (by decide +kernel)
private theorem p72_16 : Part 72 16 19 := checked (by decide +kernel)
private theorem p72_19 : Part 72 19 22 := checked (by decide +kernel)
private theorem p72_22 : Part 72 22 25 := checked (by decide +kernel)
private theorem p72_25 : Part 72 25 28 := checked (by decide +kernel)
private theorem p72_28 : Part 72 28 29 := checked (by decide +kernel)
private theorem ra72 : Rows 72 73 :=
  single (join (join (join (join p72_1 p72_4) (join p72_7 p72_10)) (join (join p72_13 p72_16) (join p72_19 p72_22))) (join p72_25 p72_28))

private theorem p73_1 : Part 73 1 4 := checked (by decide +kernel)
private theorem p73_4 : Part 73 4 7 := checked (by decide +kernel)
private theorem p73_7 : Part 73 7 10 := checked (by decide +kernel)
private theorem p73_10 : Part 73 10 13 := checked (by decide +kernel)
private theorem p73_13 : Part 73 13 16 := checked (by decide +kernel)
private theorem p73_16 : Part 73 16 19 := checked (by decide +kernel)
private theorem p73_19 : Part 73 19 22 := checked (by decide +kernel)
private theorem p73_22 : Part 73 22 25 := checked (by decide +kernel)
private theorem p73_25 : Part 73 25 28 := checked (by decide +kernel)
private theorem p73_28 : Part 73 28 29 := checked (by decide +kernel)
private theorem ra73 : Rows 73 74 :=
  single (join (join (join (join p73_1 p73_4) (join p73_7 p73_10)) (join (join p73_13 p73_16) (join p73_19 p73_22))) (join p73_25 p73_28))

theorem tableVerified : Table := by
  have allRows : Rows 26 74 :=
    (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows ra26 ra27) (joinRows ra28 ra29)) (joinRows (joinRows ra30 ra31) (joinRows ra32 ra33))) (joinRows (joinRows (joinRows ra34 ra35) (joinRows ra36 ra37)) (joinRows (joinRows ra38 ra39) (joinRows ra40 ra41)))) (joinRows (joinRows (joinRows (joinRows ra42 ra43) (joinRows ra44 ra45)) (joinRows (joinRows ra46 ra47) (joinRows ra48 ra49))) (joinRows (joinRows (joinRows ra50 ra51) (joinRows ra52 ra53)) (joinRows (joinRows ra54 ra55) (joinRows ra56 ra57))))) (joinRows (joinRows (joinRows (joinRows ra58 ra59) (joinRows ra60 ra61)) (joinRows (joinRows ra62 ra63) (joinRows ra64 ra65))) (joinRows (joinRows (joinRows ra66 ra67) (joinRows ra68 ra69)) (joinRows (joinRows ra70 ra71) (joinRows ra72 ra73)))))
  intro a ha ha'
  exact allRows a ha (by omega)

/-- Complete natural-number exclusion of the pinned four-length case. -/
theorem noPin {a b c f n : Nat}
    (ha' : a < 74) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f)
    (h1 : 14000+1000*b < 585*a+1)
    (h2 : 22000+1000*(b+f) < 585*(a+c)+2)
    (h3 : a+c ≤ 108+17*b/10)
    (fac : 2^a ∣ n+1)
    (lo : n*D a c < C*Wnum a b c f + 6*D a c)
    (hi : C*Wnum a b c f < n*D a c + 6*D a c) :
    False :=
  impossible tableVerified ha' hb hc hf h1 h2 h3 fac lo hi

end Terras93.Case97

namespace Terras93.Case97
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- The two segment caps are alternatives, not new axioms. The caller will
supply them from the weighted two-rise certificate and ordinary geometry. -/
theorem spliceNat {s t d₁ d₂ : Nat}
    (runs : s+t ≤ 97) (ht : 1 ≤ t)
    (hi : 1 ≤ s) (shift : Nat) (sh : shift = 0 ∨ shift = 2 ∧ 3 ≤ s)
    (leftLong : s ≤ 96 → d₁ ≤ 186000000000000000000)
    (rightLong : t+shift ≤ 96 → d₂ ≤ 186000000000000000000)
    (leftMid : s ≤ 94 → d₁ ≤ 74000000000000000000)
    (rightMid : t+shift ≤ 94 → d₂ ≤ 74000000000000000000)
    (leftShort : s ≤ 4 → d₁ ≤ 2000)
    (rightShort : t ≤ 4 → d₂ ≤ 2000) :
    d₁+d₂ < 205632218873398596256 := by
  omega

private theorem segSum {ss : List Segment}
    (bound : ∀ t ∈ ss, t.odds + 750000000000000000 ≤ 850000000000000000*t.runLen) :
    (ss.map Segment.odds).sum + 750000000000000000 * ss.length ≤
      850000000000000000 * (ss.map Segment.runLen).sum := by
  induction ss with
  | nil => simp
  | cons t ts ih =>
    have a := bound t (by simp)
    have b := ih (fun x hx => bound x (by simp [hx]))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.mul_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.add_le_add a b)

theorem nineRunBudget {x final k d : Nat} {starts : List Nat} (p : Nat → Bool)
    (path : BlocksCore x final k d starts) (lower : ∀ z ∈ starts, 2000 ≤ z)
    (last : 2000 ≤ final) (first : p x = true)
    (many : 9 ≤ (starts.filter p).length) (count : starts.length ≤ 97)
    (cap : ∀ s : Segment, (∀ z ∈ s.starts, 2000 ≤ z) → 2000 ≤ s.finish →
      p s.start = true → s.runLen ≤ 89 →
      s.odds + 750000000000000000 ≤ 850000000000000000*s.runLen) :
    d < 76000000000000000000 := by
  obtain ⟨ss,hlen,hcounts,hodds,_,hselect,_,_,hstarts,hends⟩ :=
    path.restart (r := 8) p first many
  have maxLen (s : Segment) (hs : s ∈ ss) : s.runLen ≤ 89 := by
    obtain ⟨pre,post,eq⟩ := List.append_of_mem hs
    have lenLower (ts : List Segment) : ts.length ≤ (ts.map Segment.runLen).sum := by
      induction ts with
      | nil => simp
      | cons t ts ih =>
        have := t.runLen_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    rw [eq] at hlen hcounts
    simp only [List.length_append, List.length_cons, List.map_append,
      List.map_cons, List.sum_append, List.sum_cons] at hlen hcounts
    have := lenLower pre
    have := lenLower post
    omega
  have step : ∀ s ∈ ss,
      s.odds + 750000000000000000 ≤ 850000000000000000*s.runLen := by
    intro s hs
    have localStart : ∀ z ∈ s.starts, 2000 ≤ z :=
      fun z hz => lower z (hstarts s hs z hz)
    have localEnd : 2000 ≤ s.finish := by
      rcases hends s hs with he | hm
      · rw [he]; exact last
      · exact lower _ hm
    exact cap s localStart localEnd (hselect s hs) (maxLen s hs)
  have sum := segSum step
  omega

theorem slopePoint {t d : Nat} (pos : 1 ≤ t) (size : t ≤ 89)
    (short : t ≤ 73 → d ≤ 100000000000000000)
    (mid : t ≤ 88 → d ≤ 61000000000000000000)
    (long : d ≤ 66000000000000000000) :
    d + 750000000000000000 ≤ 850000000000000000*t := by
  omega

end Terras93.Case97

namespace Terras93.Case97

def P : Nat := 325919355854421968365
def Q : Nat := 205632218873398596256

theorem force {k d : Nat} (lo : Q ≤ d) (hi : d < 300000000000000000000)
    (eq : k*Q=P*d) : k=P ∧ d=Q := by
  have cp : Nat.Coprime Q P := by decide +kernel
  have hv : Q ∣ P*d := by rw [← eq]; exact Nat.dvd_mul_left _ _
  have hd := cp.dvd_of_dvd_mul_left hv
  have hQ : 0 < Q := by decide +kernel
  have hup : 300000000000000000000 < Q*2 := by decide +kernel
  obtain ⟨u,hu⟩ := hd
  have e : u = 1 := by
    by_cases lt : u < 2
    · cases u with
      | zero => simp at hu; omega
      | succ => omega
    · have h := Nat.mul_le_mul_left Q (show 2 ≤ u by omega)
      omega
  rw [e,Nat.mul_one] at hu
  rw [hu] at eq
  exact ⟨Nat.eq_of_mul_eq_mul_right hQ eq,hu⟩

end Terras93.Case97

namespace Terras93.Case97
set_option maxHeartbeats 0
set_option maxRecDepth 8192

open Terras93.Case96

theorem genericControl {H s cap : Nat}
    (num : (H:ℝ)*geoReal (317/200) s ≤ cap) : Control H s cap := by
  intro n final k d starts path lower last small count
  have bd := segmentBudget path logTwoHalf logThreeRatio lower last
  have gg := geoMono (317/200:ℝ) (by norm_num) count
  have gn := geoNonneg (317/200:ℝ) (by norm_num) starts.length
  have prod := mul_le_mul_of_nonneg_right (heightSmall small).le gn
  have gprod := mul_le_mul_of_nonneg_left gg (Nat.cast_nonneg (α := ℝ) H)
  have x : (d:ℝ) ≤ cap := bd.trans (prod.trans (gprod.trans num))
  exact_mod_cast x

theorem layer152 {s cap : Nat} (num : (1707:ℝ)*geoReal (317/200) s ≤ cap) :
    Control 152 (s+10) (3*152+(3*253+(3*413+(3*667+(3*1069+cap))))) :=
  peel check152 (J := 253) (by norm_num) (
    peel check253 (J := 413) (by norm_num) (
      peel check413 (J := 667) (by norm_num) (
        peel check667 (J := 1069) (by norm_num) (
          peel check1069 (J := 1707) (by norm_num) (genericControl (by norm_num; exact num))))))

theorem layer88 {s cap : Nat} (num : (1707:ℝ)*geoReal (317/200) s ≤ cap) :
    Control 88 (s+12) (3*88+(3*152+(3*253+(3*413+(3*667+(3*1069+cap)))))) :=
  peel check88 (J := 152) (by norm_num) (layer152 num)

theorem ctrl88_97 : Control 88 97 299999999999999999999 :=
  layer88 (s := 85) (cap := 299999999999999992073) (by norm_num [geoReal])

theorem ctrl88_96 : Control 88 96 186000000000000000000 :=
  layer88 (s := 84) (cap := 185999999999999992074) (by norm_num [geoReal])

theorem ctrl88_94 : Control 88 94 74000000000000000000 :=
  layer88 (s := 82) (cap := 73999999999999992074) (by norm_num [geoReal])

theorem ctrl152_94 : Control 152 94 186000000000000000000 :=
  layer152 (s := 84) (cap := 185999999999999992338) (by norm_num [geoReal])

theorem ctrl152_92 : Control 152 92 74000000000000000000 :=
  layer152 (s := 82) (cap := 73999999999999992338) (by norm_num [geoReal])

theorem small4 : Control 152 4 2000 := genericControl (by norm_num [geoReal])

theorem compressed (s : Segment)
    (hl : ∀ z ∈ s.starts, 2000 ≤ z) (hy : 2000 ≤ s.finish)
    (small : belowHeight 84 s.start = true) (size : s.runLen ≤ 89) :
    s.odds + 750000000000000000 ≤ 850000000000000000*s.runLen := by
  have hb : s.start+1 < 2^84 := of_decide_eq_true small
  have hx : s.start+1 < 2^88 := by omega
  apply slopePoint s.runLen_pos size
  · exact fun h => (show Control 88 73 100000000000000000 from
      genericControl (by norm_num [geoReal])) s.blocks hl hy hx h
  · exact fun h => (show Control 88 88 61000000000000000000 from
      genericControl (by norm_num [geoReal])) s.blocks hl hy hx h
  · have control : Control 88 89 66000000000000000000 :=
      peel check88 (J := 152) (s := 87) (D := 65999999999999999736)
        (by norm_num) (genericControl (by norm_num [geoReal]))
    exact control s.blocks hl hy hx size

theorem excludeCut {n y k d u : Nat} {pre post : List Nat}
    (path : BlocksCore n y k d (pre++u::post)) (lower : ∀ x ∈ pre++u::post, 2000 ≤ x)
    (last : 2000 ≤ y) (init : n+1 < 2^88)
    (count : (pre++u::post).length ≤ 97) (q : Q ≤ d)
    (len : 1 ≤ pre.length) :
    2^88 ≤ u+1 ∧ (3 ≤ pre.length → 2^152 ≤ u+1) := by
  obtain ⟨mid,k₁,d₁,k₂,d₂,left,right,_,hd⟩ := path.splitList
  have hmid := right.starts_head
  subst mid
  have ul := lower u (by simp)
  have hl : ∀ x ∈ pre, 2000 ≤ x := fun x hx => lower x (by simp [hx])
  have hr : ∀ x ∈ u::post, 2000 ≤ x := fun x hx => lower x (by simp [hx])
  have sum : pre.length+(u::post).length ≤ 97 := by simpa only [List.length_append] using count
  have ht : 1 ≤ (u::post).length := by simp
  have A := ctrl88_96 left hl ul init
  have B := ctrl88_94 left hl ul init
  have C1 := small4 left hl ul (by omega : n+1<2^152)
  unfold Q at q
  constructor
  · by_contra! small
    have h := spliceNat sum ht len 0 (.inl rfl) A
      (ctrl88_96 right hr last small) B (ctrl88_94 right hr last small)
      C1 (small4 right hr last (by omega : u+1<2^152))
    omega
  · intro l
    by_contra! small
    have h := spliceNat sum ht len 2 (.inr ⟨rfl,l⟩) A
      (fun h => ctrl152_94 right hr last small (by omega)) B
      (fun h => ctrl152_92 right hr last small (by omega)) C1
      (small4 right hr last small)
    omega

theorem suffixHigh {n y k d : Nat} {s : List Nat}
    (path : BlocksCore n y k d s) (lower : ∀ x ∈ s, 2000 ≤ x)
    (last : 2000 ≤ y) (init : n+1 < 2^88)
    (count : s.length ≤ 97) (q : Q ≤ d)
    (pre post : List Nat) (eq : s = pre++post) (len : 1 ≤ pre.length) :
    ∀ u ∈ post, 2^88 ≤ u+1 ∧ (3 ≤ pre.length → 2^152 ≤ u+1) := by
  intro u hu
  obtain ⟨xs,ys,e⟩ := List.append_of_mem hu
  rw [e,← List.append_assoc] at eq
  rw [eq] at path lower count
  obtain ⟨l,h⟩ := excludeCut (pre := pre++xs) path lower last init count q
    (by rw [List.length_append]; omega)
  exact ⟨l,fun a => h (by rw [List.length_append]; omega)⟩

end Terras93.Case97

namespace Terras93.Case97
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def E : ℕ := 2^152-1

theorem singleLog {x p y a b : Nat} (hx : 0 < x) (hy : 0 < y)
    (ho : AuditLocal.run 1 a x p) (he : AuditLocal.run 0 b p y) :
    0 ≤ logGap (a+b) a + (Real.log y - Real.log x) ∧
    logGap (a+b) a + Real.log y ≤ Real.log ((x:ℝ)+1) := by
  have hxR : (0:ℝ)<x := by exact_mod_cast hx
  have hyR : (0:ℝ)<y := by exact_mod_cast hy
  have eq : (3:ℝ)^a*((x:ℝ)+1)=(2:ℝ)^a*((p:ℝ)+1) := by
    exact_mod_cast AuditLocal.odd_scale ho
  have even : (p:ℝ)=(2:ℝ)^b * (y:ℝ) := by exact_mod_cast AuditLocal.even_scale he
  have powLe : (2:ℝ)^a ≤ 3^a := by gcongr; norm_num
  rw [even] at eq
  have main : (3:ℝ)^a*x ≤ (2:ℝ)^(a+b)*y := by
    rw [pow_add]
    linarith only [eq,powLe]
  have up : (2:ℝ)^(a+b)*y ≤ (3:ℝ)^a*((x:ℝ)+1) := by
    rw [pow_add]
    linarith only [eq,show (0:ℝ) ≤ 2^a by positivity]
  have hl := Real.log_le_log (by positivity) main
  have hu := Real.log_le_log (by positivity) up
  rw [Real.log_mul (by positivity) hxR.ne', Real.log_mul (by positivity) hyR.ne',
    Real.log_pow,Real.log_pow] at hl
  rw [Real.log_mul (by positivity) hyR.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at hu
  unfold logGap
  constructor <;> linarith only [hl,hu]

theorem tailNonneg {x y k d : Nat} {s : List Nat} (p : BlocksCore x y k d s) :
    0 ≤ logGap k d + (Real.log y - Real.log x) := by
  induction p with
  | nil => simp [logGap]
  | cons hx hy _ _ ho he _ ih =>
    have h := (singleLog hx hy ho he).1
    simp only [logGap,Nat.cast_add] at h ih ⊢
    linarith only [h,ih]

theorem upperTail {x y k d L F : Nat} {s : List Nat} (p : BlocksCore x y k d s)
    (fp : 0 < F) (count : s.length ≤ L) (large : ∀ z ∈ s, F ≤ z) :
    logGap k d + (Real.log y - Real.log x) ≤ (L:ℝ)/F := by
  have budget := blockPathLogBudget p.toBlocks
  have sums := reciprocalBound fp s large
  exact (budget.trans sums).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity))

theorem blockEq {x p y a b : Nat} (ho : AuditLocal.run 1 a x p)
    (he : AuditLocal.run 0 b p y) :
    3^a*(x+1)+(2^b-1)*2^a=2^(a+b)*(y+1) := by
  have h : 0 < 2^b := Nat.pow_pos (by decide)
  rw [AuditLocal.odd_scale ho, AuditLocal.even_scale he,
    Nat.mul_comm (2^b-1), ← Nat.mul_add, Nat.pow_add, Nat.mul_assoc]
  congr 1
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem offsetEq {n p x q y a b c f : Nat}
    (h1 : AuditLocal.run 1 a n p) (h2 : AuditLocal.run 0 b p x)
    (h3 : AuditLocal.run 1 c x q) (h4 : AuditLocal.run 0 f q y) :
    D a c * n + Wnum a b c f = 2^(a+b+c+f)*(y+1) := by
  unfold Wnum D
  calc
    _ = 3^c*(3^a*(n+1)+(2^b-1)*2^a) + (2^f-1)*2^(a+b+c) := by
      rw [pow_add 3]
      ring
    _ = 2^(a+b)*(3^c*(x+1)+(2^f-1)*2^c) := by
      rw [blockEq h1 h2, pow_add 2 (a+b) c]
      ring
    _ = _ := by rw [blockEq h3 h4, Nat.add_assoc (a+b) c f,
                     pow_add 2 (a+b), mul_assoc]


noncomputable def W (a b c f : Nat) := (Wnum a b c f : ℝ) / (D a c:ℝ)

theorem Wpos (a b c f : Nat) : 0 < W a b c f := by
  have dp : 0 < D a c := Nat.pow_pos (by decide)
  have wp : 0 < Wnum a b c f := by unfold Wnum; omega
  unfold W
  positivity

theorem twoShift {n p x q y a b c f : Nat}
    (h1 : AuditLocal.run 1 a n p) (h2 : AuditLocal.run 0 b p x)
    (h3 : AuditLocal.run 1 c x q) (h4 : AuditLocal.run 0 f q y) :
    logGap (a+b+c+f) (a+c) + Real.log ((y:ℝ)+1) =
      Real.log ((n:ℝ)+W a b c f) := by
  have dp : (0:ℝ)<D a c := by unfold D; positivity
  have wp := Wpos a b c f
  have eq : (3:ℝ)^(a+c)*((n:ℝ)+W a b c f)=(2:ℝ)^(a+b+c+f)*((y:ℝ)+1) := by
    have data : (D a c:ℝ)*n + Wnum a b c f = (2:ℝ)^(a+b+c+f)*((y:ℝ)+1) := by
      exact_mod_cast offsetEq h1 h2 h3 h4
    rw [← data, show (3:ℝ)^(a+c)=(D a c:ℝ) by unfold D; push_cast; rfl,
      mul_add,W,mul_div_cancel₀ _ dp.ne']
  have lg := congrArg Real.log eq
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow] at lg
  unfold logGap
  linarith only [lg]

theorem thirdShift {y z t e g : Nat} (ht : 0 < t)
    (h5 : AuditLocal.run 1 e y z) (h6 : AuditLocal.run 0 g z t) :
    logGap (e+g) e + Real.log t - Real.log ((y:ℝ)+1) =
      Real.log z - Real.log ((z:ℝ)+1) := by
  have tp : (0:ℝ)<t := by exact_mod_cast ht
  have odd : (3:ℝ)^e*((y:ℝ)+1)=(2:ℝ)^e*((z:ℝ)+1) := by
    exact_mod_cast AuditLocal.odd_scale h5
  have even : (z:ℝ)=(2:ℝ)^g*(t:ℝ) := by exact_mod_cast AuditLocal.even_scale h6
  have lg := congrArg Real.log odd
  have le := congrArg Real.log even
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow] at lg
  rw [Real.log_mul (by positivity) tp.ne',Real.log_pow] at le
  simp only [logGap,Nat.cast_add]
  linarith only [lg,le]


theorem smallAdd {z : Nat} (hz : E ≤ z) :
    0 ≤ Real.log ((z:ℝ)+1) - Real.log z ∧
    Real.log ((z:ℝ)+1) - Real.log z ≤ 1/(E:ℝ) := by
  have ep : (0:ℝ)<E := by norm_num [E]
  have ez : (E:ℝ) ≤ z := by exact_mod_cast hz
  have zp := ep.trans_le ez
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log zp (by linarith))
  · have l := Real.log_le_sub_one_of_pos (show 0 < ((z:ℝ)+1)/z by positivity)
    rw [Real.log_div (by positivity) zp.ne', add_div, div_self zp.ne'] at l
    linarith only [l,one_div_le_one_div_of_le ep ez]

theorem shiftBound {n p x q y z t a b c f e g k d : Nat} {s : List Nat}
    (h1 : AuditLocal.run 1 a n p) (h2 : AuditLocal.run 0 b p x)
    (h3 : AuditLocal.run 1 c x q) (h4 : AuditLocal.run 0 f q y)
    (h5 : AuditLocal.run 1 e y z) (h6 : AuditLocal.run 0 g z t)
    (tail : BlocksCore t n k d s) (ht : E ≤ t) (count : s.length ≤ 94)
    (large : ∀ j ∈ s, E ≤ j) :
    let gap := logGap (a+b+(c+f+(e+g+k))) (a+(c+(e+d)))
    let L := Real.log ((n:ℝ)+W a b c f) - Real.log n
    gap - 94/(E:ℝ) ≤ L ∧ L ≤ gap + 1/(E:ℝ) := by
  have ep : 0 < E := by decide +kernel
  have hz : E ≤ z := by
    rw [AuditLocal.even_scale h6]
    exact ht.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have pair := twoShift h1 h2 h3 h4
  have last := thirdShift (ep.trans_le ht) h5 h6
  have lo := tailNonneg tail
  have hi := upperTail tail ep count large
  obtain ⟨zlo,zhi⟩ := smallAdd hz
  dsimp only
  simp only [logGap,Nat.cast_add] at pair last lo hi ⊢
  constructor <;> linarith only [pair,last,lo,hi,zlo,zhi]

theorem pinReal {n w gap : ℝ} (np : 0 < n) (wp : 0 < w) (small : n < 2^74)
    (flo : 1/((C:ℝ)+1) < gap) (fhi : gap < 1/(C:ℝ))
    (lo : gap-94/(E:ℝ) ≤ Real.log (n+w)-Real.log n)
    (hi : Real.log (n+w)-Real.log n ≤ gap+1/(E:ℝ)) :
    n < C*w+6 ∧ (C:ℝ)*w < n+6 := by
  have l := Real.log_le_sub_one_of_pos (show 0 < (n+w)/n by positivity)
  have r := Real.log_le_sub_one_of_pos (show 0 < n/(n+w) by positivity)
  rw [Real.log_div (by positivity) np.ne'] at l
  rw [Real.log_div np.ne' (by positivity)] at r
  have hl : (1/((C:ℝ)+1)-94/(E:ℝ)+1)*n < n+w :=
    (lt_div_iff₀ np).mp (by linarith only [flo,l,lo])
  have hr : (1-1/(C:ℝ)-1/(E:ℝ))*(n+w) < n :=
    (lt_div_iff₀ (by positivity)).mp (by linarith only [fhi,r,hi])
  norm_num [C,E] at hl hr small ⊢
  constructor <;> linarith only [hl,hr,small]

theorem pinNatural {n a b c f : Nat}
    (pin : (n:ℝ) < C*W a b c f+6 ∧ (C:ℝ)*W a b c f < n+6) :
    n*D a c < C*Wnum a b c f + 6*D a c ∧ C*Wnum a b c f < n*D a c+6*D a c := by
  have dp : (0:ℝ) < D a c := by unfold D; positivity
  unfold W at pin
  have l := mul_lt_mul_of_pos_right pin.1 dp
  have r := mul_lt_mul_of_pos_right pin.2 dp
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ dp.ne'] at l
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ dp.ne'] at r
  exact_mod_cast And.intro l r

theorem exactBracket :
    1/((C:ℝ)+1) < logGap P Q ∧ logGap P Q < 1/(C:ℝ) ∧
    (recordSeed:ℝ)*logGap P Q < 210/1000 := by
  have h2 := logTwoFence
  have h3 := logThreeFence
  norm_num [logGap,P,Q,C,recordSeed,logTwoHi,logTwoLo,logThreeHi,logThreeLo,
    logThreeHalvesHi,logThreeHalvesLo,logScale] at h2 h3 ⊢
  constructor
  · linarith only [h2,h3]
  · constructor <;> linarith only [h2,h3]

theorem forceGap {k d : Nat} (lo : Q ≤ d) (hi : d < 300000000000000000000)
    (pos : 0 < logGap k d) (near : (recordSeed:ℝ)*logGap k d < 1001/1000) :
    logGap k d = logGap P Q := by
  have lower := exactBracket.1
  have upper := exactBracket.2.2
  have l2 := logTwoHalf
  have tiny : (d:ℝ)*logGap P Q < Real.log 2 := by
    have hr : (d:ℝ)<300000000000000000000 := by exact_mod_cast hi
    have hp : 0 < logGap P Q := lt_trans (by positivity) lower
    have b := mul_lt_mul_of_pos_right hr hp
    norm_num [recordSeed] at upper
    linarith only [b,upper,l2]
  have other : (Q:ℝ)*logGap k d < Real.log 2 := by
    norm_num [Q,recordSeed] at near ⊢
    linarith only [near,l2]
  have hp : 0 < logGap P Q := lt_trans (by positivity) lower
  have eq : ((k*Q:Nat):ℝ)*Real.log 2-((P*d:Nat):ℝ)*Real.log 2 =
      (Q:ℝ)*logGap k d - d*logGap P Q := by
    simp only [logGap,Nat.cast_mul]; ring
  have dp : 0 ≤ (d:ℝ)*logGap P Q := by positivity
  have qp : 0 ≤ (Q:ℝ)*logGap k d := by positivity
  have det : k*Q=P*d := by
    rcases lt_trichotomy (k*Q) (P*d) with h|h|h
    · have le : ((k*Q:Nat):ℝ)+1 ≤ ((P*d:Nat):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      have bad := mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ Real.log 2)
      linarith only [bad,eq,tiny,qp]
    · exact h
    · have le : ((P*d:Nat):ℝ)+1 ≤ ((k*Q:Nat):ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      have bad := mul_le_mul_of_nonneg_right le (by linarith : 0 ≤ Real.log 2)
      linarith only [bad,eq,other,dp]
  obtain ⟨hk,hd⟩ := force lo hi det
  rw [hk,hd]

end Terras93.Case97

namespace Terras93.Case97
set_option maxHeartbeats 0
set_option maxRecDepth 8192


theorem lowCorrection {n y k d : ℕ} {s : List Nat}
    (path : BlocksCore n y k d s) (big : recordSeed < n) (fail : n ≤ y)
    (count : s.length ≤ 97) (first : 209/1000 < (recordSeed:ℝ)*logGap k d)
    (high : ∀ x ∈ s.drop 1, 2^88 ≤ x+1) :
    y = n ∧ n+1 < 2^74 ∧ (recordSeed:ℝ)*logGap k d < 1001/1000 := by
  cases path with
  | nil => norm_num [logGap] at first
  | @cons n p x y a b k d tail hn hx ha hb ho he path =>
    have large : ∀ z ∈ tail, 2^88-1 ≤ z := by
      intro z hz
      have zu := high z (by simpa using hz)
      omega
    simp only [List.length_cons] at count
    have t := upperTail (L := 96) path (by decide) (by omega) large
    have c := (singleLog hn hx ho he).2
    have back : y=n := by
      by_contra! h
      have more : (n:ℝ)+1 ≤ y := by exact_mod_cast (show n+1 ≤ y by omega)
      have lc := Real.log_le_log (by positivity) more
      norm_num [logGap,recordSeed] at first t c
      linarith only [first,t,c,lc]
    subst y
    have c' := blockLogBudget hn hx ho he
    have h : logGap (a+b+k) (a+d) < 1/(n:ℝ)+96/((2^88-1:Nat):ℝ) := by
      simp only [logGap,Nat.cast_add] at c' t ⊢
      linarith only [c',t]
    refine ⟨rfl,?_,?_⟩
    · by_contra! hh
      have hlow : ((2^74-1:Nat):ℝ) ≤ n := by
        exact_mod_cast (show 2^74-1 ≤ n by omega)
      have p := one_div_le_one_div_of_le (by norm_num) hlow
      norm_num [recordSeed] at first h p
      linarith only [first,h,p]
    · have p := one_div_le_one_div_of_le (show (0:ℝ)<recordSeed by norm_num [recordSeed])
        (show (recordSeed:ℝ) ≤ n by exact_mod_cast big.le)
      norm_num [recordSeed] at h p ⊢
      linarith only [h,p]

theorem logGapBetween (k d : ℕ) (hd : d < 300000000000000000000)
    (hgap : 0 < logGap k d) :
    209/1000 < (recordSeed:ℝ)*logGap k d := by
  have h := Terras93.logGapRow1 k d (by omega) hgap
  change (209:ℝ) < 1000*(recordSeed:ℝ)*logGap k d at h
  linarith only [h]

theorem highHeight {x H : Nat} (h : 2^H ≤ x+1) : (H:ℝ) ≤ height x := by
  by_contra! hlt
  exact (not_lt_of_ge h) (Case96.heightConverse hlt)


theorem closedTriple {n p x q y z t a b c f e g k d : Nat} {s : List Nat}
    (small : n+1 < 2^74) (highX : 2^88 ≤ x+1) (highY : 2000 ≤ y)
    (highT : 2^152 ≤ t+1) (np : 0 < n)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (hg : 1 ≤ g)
    (h1 : AuditLocal.run 1 a n p) (h2 : AuditLocal.run 0 b p x)
    (h3 : AuditLocal.run 1 c x q) (h4 : AuditLocal.run 0 f q y)
    (h5 : AuditLocal.run 1 e y z) (h6 : AuditLocal.run 0 g z t)
    (tail : BlocksCore t n k d s) (count : s.length ≤ 94)
    (large : ∀ j ∈ s, E ≤ j)
    (gap : logGap (a+b+(c+f+(e+g+k))) (a+(c+(e+d))) = logGap P Q) :
    False := by
  have init : n+1 < 2^88 := by omega
  have H0 := heightSmall small
  have H1 := highHeight highX
  have H3 := highHeight highT
  norm_num at H0 H1 H3
  have p1 := heightEvenOddBundle logTwoHalf logThreeRatio
    (show 2000 ≤ x by omega) h1 h2
  have p2 := heightEvenOddBundle logTwoHalf logThreeRatio highY h3 h4
  have p3 := heightEvenOddBundle logTwoHalf logThreeRatio
    (show 2000 ≤ t by omega) h5 h6
  have H2 : 96 < height y := by
    have gl : (1:ℝ) ≤ g := by exact_mod_cast hg
    linarith only [H3,p3,oddRunHeight h5,gl]
  have bound : a < 74 := by
    exact_mod_cast (show (a:ℝ) < 74 by linarith only [H0,oddRunHeight h1])
  have gate1 : 14000+1000*b < 585*a+1 := by
    exact_mod_cast (show 14000+1000*(b:ℝ) < 585*a+1 by linarith only [p1,H0,H1])
  have gate2 : 22000+1000*(b+f) < 585*(a+c)+2 := by
    exact_mod_cast (show 22000+1000*((b:ℝ)+f)<585*((a:ℝ)+c)+2 by
      linarith only [p1,p2,H0,H2])
  have gate3 := Case96.pairCap Case96.check88 ha hb hc init h1 h2 h3
  have fac : 2^a ∣ n+1 := by
    obtain ⟨u,_,hu,_⟩ := AuditLocal.odd_factor h1
    exact ⟨u,hu⟩
  have tE : E ≤ t := by unfold E; omega
  have shift := shiftBound h1 h2 h3 h4 h5 h6 tail tE count large
  dsimp only at shift
  rw [gap] at shift
  have pin := pinReal (n := (n:ℝ)) (by exact_mod_cast np) (Wpos a b c f)
    (by exact_mod_cast (show n < 2^74 by omega))
    exactBracket.1 exactBracket.2.1 shift.1 shift.2
  obtain ⟨lo,hi⟩ := pinNatural pin
  exact noPin bound hb hc hf gate1 gate2 gate3 fac lo hi

theorem extractThree {n k d : Nat} {s : List Nat}
    (path : BlocksCore n n k d s) (lower : ∀ x ∈ s, 2000 ≤ x)
    (small : n+1 < 2^74) (count : s.length ≤ 97) (len : 4 ≤ s.length)
    (h1 : ∀ x ∈ s.drop 1, 2^88 ≤ x+1) (h3 : ∀ x ∈ s.drop 3, 2^152 ≤ x+1)
    (gap : logGap k d = logGap P Q) : False := by
  cases path with
  | nil => simp at len
  | @cons n p x final a b k₁ d₁ s₁ hn hx ha hb ho₁ he₁ p₁ =>
    cases p₁ with
    | nil => simp at len
    | @cons x q y final c f k₂ d₂ s₂ hx' hy hc hf ho₂ he₂ p₂ =>
      cases p₂ with
      | nil => simp at len
      | @cons y z t final e g k₃ d₃ s₃ hy' ht he hg ho₃ he₃ p₃ =>
        simp only [List.length_cons] at count len
        have ne : s₃ ≠ [] := by intro bad; simp [bad] at len
        have highX := h1 x (by simp)
        have highY := lower y (by simp)
        have highT := h3 t (by simpa using blockStartMem p₃ ne)
        have large : ∀ j ∈ s₃, E ≤ j := by
          intro j hj
          have u := h3 j (by simpa using hj)
          unfold E
          omega
        exact closedTriple small highX highY highT hn ha hb hc hf hg
          ho₁ he₁ ho₂ he₂ ho₃ he₃ p₃ (by omega) large gap


theorem highCase {n y k d : Nat} {s : List Nat}
    (path : BlocksCore n y k d s) (lower : ∀ x ∈ s, 2000 ≤ x)
    (last : 2000 ≤ y) (init : n+1 < 2^88) (count : s.length ≤ 97)
    (big : recordSeed < n) (fail : n ≤ y) (pos : 0 < logGap k d) :
    d < Q := by
  by_contra! q
  have len : 4 ≤ s.length := by
    by_contra! short
    have h := small4 path lower last (by omega : n+1<2^152) (by omega)
    unfold Q at q
    omega
  have high1 : ∀ x ∈ s.drop 1, 2^88 ≤ x+1 := by
    intro x hx
    exact (suffixHigh path lower last init count q (s.take 1) (s.drop 1)
      (List.take_append_drop ..).symm (by rw [List.length_take]; omega) x hx).1
  have high3 : ∀ x ∈ s.drop 3, 2^152 ≤ x+1 := by
    intro x hx
    have cut := suffixHigh path lower last init count q (s.take 3) (s.drop 3)
      (List.take_append_drop ..).symm (by rw [List.length_take]; omega) x hx
    exact cut.2 (by rw [List.length_take]; omega)
  have cap : d < 300000000000000000000 := by
    have b := ctrl88_97 path lower last init count
    omega
  have first := logGapBetween _ _ cap pos
  obtain ⟨back,small,near⟩ := lowCorrection path big fail count first high1
  have gap := forceGap q cap pos near
  subst y
  exact extractThree path lower small count len high1 high3 gap

end Terras93.Case97

namespace Terras93.Case97
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem geo97Bound :
    geoReal (317/200:ℝ) 97 ≤ 43220000000000000000 := by
  have h := geoRealClosed (317/200:ℝ) 97
  have hnum : (317/200:ℝ)^97 - 1 ≤ (317/200-1)*43220000000000000000 := by norm_num
  linarith only [h, hnum]

private theorem rhinHeightBound (n k j : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkcap : k < 2^(j+2))
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 97/(n:ℝ)) :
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
per dyadic band, starting already below 2^76. -/
theorem rhinDyadicTail (j : ℕ) (hj : 76 ≤ j) :
    43220000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) < (2:ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, show (76:ℝ) ≤ j by exact_mod_cast hj]

/-- Rhin's bound is an explicit premise; the induction on dyadic bands,
the 97-run geometric sum and the last numerical cutoff are proved here. -/
theorem rhinCutoff97 (n k d : ℕ) (L : ℝ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hkd : k ≤ 2*d)
    (hrhin : (k:ℝ)^(-(133/10:ℝ)) ≤ L) (hsmall : L ≤ 97/(n:ℝ))
    (hheight : (d:ℝ) ≤ geoReal (317/200:ℝ) 97 *
      (Real.log ((n:ℝ)+1) / Real.log 2)) :
    d < 46000000000000000000000 := by
  let j := d.log2
  have hd : d ≠ 0 := by omega
  have hlo : 2^j ≤ d := Nat.log2_self_le hd
  have hhi : d < 2^(j+1) := Nat.lt_log2_self
  have hkcap : k < 2^(j+2) := by
    rw [pow_succ]
    omega
  have hlog := rhinHeightBound n k j L hn hk hkcap hrhin hsmall
  have hgeo := geoNonneg (317/200:ℝ) (by norm_num) 97
  have hbound : (d:ℝ) ≤ 43220000000000000000 * (7 + (133/10:ℝ)*((j:ℝ)+2)) :=
    hheight.trans ((mul_le_mul_of_nonneg_left hlog.le hgeo).trans
      (mul_le_mul_of_nonneg_right geo97Bound (by positivity)))
  have hlast : j ≤ 75 := by
    by_contra! h
    have hbad := hbound.trans_lt (rhinDyadicTail j (by omega))
    exact (not_lt_of_ge (show (2:ℝ)^j ≤ d by exact_mod_cast hlo)) hbad
  have hcap : (d:ℝ) < 46000000000000000000000 := by
    linarith only [hbound, show (j:ℝ) ≤ 75 by exact_mod_cast hlast]
  exact_mod_cast hcap

private theorem oddCountLength (n k : ℕ) : oddCount n k ≤ k := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    rw [oddCount]
    omega

theorem crossingCutoff97 (rhin : PublishedRhin) (n k : ℕ)
    (hn : 1 ≤ n) (cross : FirstCrossing n k)
    (hsmall : (n:ℝ)*logGap k (oddCount n k) ≤ 97)
    (hheight : (oddCount n k:ℝ) ≤ height n * geoReal (317/200:ℝ) 97) :
    oddCount n k < 46000000000000000000000 := by
  by_cases hzero : oddCount n k = 0
  · rw [hzero]; decide
  obtain ⟨hk, hkd⟩ := crossingLengthBounds n k cross hzero
  have hr := rhin k (oddCount n k) hk (oddCountLength n k)
  have hg : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  rw [abs_of_pos hg] at hr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := (le_div_iff₀ hn').mpr ((mul_comm _ _).le.trans hsmall)
  rw [mul_comm] at hheight
  exact rhinCutoff97 n k (oddCount n k) (logGap k (oddCount n k))
    hn (by omega) hkd hr hs hheight

theorem logGapLargeCount (k d : ℕ)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3)
    (hsmall : (28*10^18:ℝ)*((k:ℝ)*Real.log 2 - d*Real.log 3) ≤ 97) :
    127000000000000000 < d := by
  apply logGapLargeCountOfRow 9881527843552324 6234549927241963
    (28*10^18) 97 127000000000000000 k d (by decide)
    (by decide +kernel) (by decide +kernel) hgap
  norm_num at hsmall ⊢
  exact hsmall

theorem counterexampleLargeCount
    (hVerified : ∀ a j : ℕ, 2 ≤ a → a ≤ 28*10^18 →
      FirstCrossing a j → orbit a j < a)
    (n k : ℕ) (hn : 2 ≤ n) (hc : FirstCrossing n k) (hnodrop : n ≤ orbit n k)
    (hs : runCount n k ≤ 97)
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
    (runs : runCount n k ≤ 97) :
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
    (count : data.starts.length ≤ 97) (fpos : 0 < F) (hpos : 0 < H)
    (lower : ∀ x ∈ data.starts, F ≤ x)
    (few : (data.starts.filter (belowHeight H)).length ≤ r) :
    (recordSeed:ℝ)*logGap k (oddCount n k) <
      (r:ℝ)*((recordSeed:ℝ)/F) + 97*((recordSeed:ℝ)/((2^H-1:Nat):ℝ)) := by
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
    (count : starts.length ≤ 97)
    (numeric : (H:ℝ)*(geoReal (317/200) (97-r) + r) < (cap:ℝ)) : d < cap := by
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

theorem logGapRow1 (k d : ℕ) (hd : d < 46000000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (9:ℝ) < 10000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 49373105075258054570781 31150961018190238869556
    2727782575569043909543559 1721039188200292347893905
    (10000*recordSeed) 9 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow3 (k d : ℕ) (hd : d < 76000000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (23800:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 43497921996957973433 27444133206411171953
    79641170620168673833 50247984153525417450
    (1000*recordSeed) 23800 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

theorem logGapRow4 (k d : ℕ) (hd : d < 3300000000000000000)
    (hgap : 0 < (k:ℝ)*Real.log 2 - d*Real.log 3) :
    (357000:ℝ) < 1000*(recordSeed:ℝ)*((k:ℝ)*Real.log 2-d*Real.log 3) := by
  have h := logGapOfRow 630118245525664765 397560349370386783
    6724555128221608268 4242721909926539673
    (1000*recordSeed) 357000 k d (by decide) (by decide) (by decide)
    (lt_trans hd (by decide)) (by decide +kernel) (by decide +kernel) hgap
  push_cast at h
  exact h

def Target97 : Prop :=
  ∀ n k : Nat, 2 ≤ n → FirstCrossing n k → runCount n k ≤ 97 → orbit n k < n

theorem terras97
    (seedRange : PublishedSeedRange) (record : PublishedRecordBound)
    (rhin : PublishedRhin) : Target97 := by
  intro n k hn cross countRuns
  by_contra! fail
  obtain ⟨data⟩ := getFailureData hn cross fail
  have bigger := seedAfterRecord seedRange record data hn cross fail countRuns
  have lowerN : 2000 ≤ n := by unfold recordSeed at bigger; omega
  have lower : ∀ x ∈ data.starts, 2000 ≤ x :=
    fun x hx => lowerN.trans (data.startBounds x hx).1
  have last := lowerN.trans fail
  have count : data.starts.length ≤ 97 := by rw [← data.count]; exact countRuns
  have npos : 0 < n := by omega
  have realCount : (runCount n k:ℝ) ≤ 97 := by exact_mod_cast countRuns
  have product := runProductBound data npos fail
  have product97 : (n:ℝ)*logGap k (oddCount n k) ≤ 97 := product.le.trans realCount
  have gapPos : 0 < logGap k (oddCount n k) := firstCrossingLogGap n k cross
  have Hnon : 0 ≤ height n := by
    unfold height
    exact div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) logTwoHalf)
  have budget := segmentBudget data.blocks logTwoHalf logThreeRatio lower last
  have geo := geoMono (317/200:ℝ) (by norm_num) count
  have height97 : (oddCount n k:ℝ) ≤ height n * geoReal (317/200) 97 :=
    budget.trans (mul_le_mul_of_nonneg_left geo Hnon)
  have cap1 := crossingCutoff97 rhin n k (by omega) cross product97 height97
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
        97*((recordSeed:ℝ)/((2^88-1:Nat):ℝ)) < 9/10000 := by norm_num [recordSeed]
    linarith only [row1, bd, num]
  have first88 := initiallyBelow (H := 88) data crowd1
  have cap2 := highCase data.blocks lower last first88 count bigger fail gapPos
  have row2 := logGapRow2 k (oddCount n k) cap2 gapPos
  change (8020:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row2

  have crowd2 : 9 ≤ (data.starts.filter (belowHeight 84)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 84) (F := recordSeed) (r := 8)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (8:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        97*((recordSeed:ℝ)/((2^84-1:Nat):ℝ)) < 802/100 := by norm_num [recordSeed]
    linarith only [row2, bd, num]
  have first84 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 84)).length)
  have cap3 := nineRunBudget (belowHeight 84) data.blocks lower last
    (decide_eq_true first84) crowd2 count compressed
  have row3 := logGapRow3 k (oddCount n k) cap3 gapPos
  change (23800:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row3
  have crowd3 : 16 ≤ (data.starts.filter (belowHeight 76)).length := by
    by_contra! few
    have bd := scaledShortStarts (H := 76) (F := recordSeed) (r := 15)
      data npos fail count recordPos (by decide) recordLower (by omega)
    have num : (15:ℝ)*((recordSeed:ℝ)/(recordSeed:ℝ)) +
        97*((recordSeed:ℝ)/((2^76-1:Nat):ℝ)) < 238/10 := by norm_num [recordSeed]
    linarith only [row3, bd, num]

  have first76 := initiallyBelow data (by omega : 0 < (data.starts.filter (belowHeight 76)).length)
  have cap4 : oddCount n k < 3300000000000000000 := by
    apply restartCap (H := 76) (r := 15) data.blocks lower last first76 crowd3 count
    norm_num [geoReal]
  have row4 := logGapRow4 k (oddCount n k) cap4 gapPos
  change (357000:ℝ) < 1000*(recordSeed:ℝ)*logGap k (oddCount n k) at row4
  have scaledSmall : (recordSeed:ℝ)*logGap k (oddCount n k) < 97 := by
    have ord : (recordSeed:ℝ) ≤ n := by exact_mod_cast bigger.le
    have weak := mul_le_mul_of_nonneg_right ord gapPos.le
    exact (lt_of_le_of_lt weak product).trans_le realCount
  linarith only [row4, scaledSmall]

#check terras97
end Terras93.Case97

#print axioms Terras93.Case97.terras97
