import Terras93.RunBudgets
import Terras93.PairSoundness
import Terras93.WeightedTheorem
import Terras93.LogRatio

namespace Terras93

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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem normalNumeric :
    210 + (119303/1000:ℝ)*geoReal (317/200) 90 + 153 < 205200000000000000000 := by
  norm_num [geoReal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem exceptionalNumeric :
    87 + (127:ℝ)*geoReal (317/200) 89 < 205200000000000000000 := by
  norm_num [geoReal]

theorem lowHeightCap {n final k d : Nat} {starts : List Nat}
    (path : BlocksCore n final k d starts)
    (lower : ∀ x ∈ starts, 2000 ≤ x) (last : 2000 ≤ final)
    (small : n+1 < 2^76) (count : starts.length ≤ 93) :
    d < 205200000000000000000 := by
  cases path with
  | nil => decide
  | @cons n z1 x2 final a b k1 d1 starts1 hn hx2 ha hb ho1 he1 p1 =>
    have H1 := heightSmall small
    norm_num at H1
    have upperA := oddRunHeight ho1
    have all1 : ∀ x ∈ starts1, 2000 ≤ x := by
      intro x hx
      exact lower x (by simp [hx])
    have lower2 := headLower p1 all1 last
    cases p1 with
    | nil =>
      have h : (a:ℝ)<76 := lt_of_le_of_lt upperA H1
      exact_mod_cast (show (a:ℝ)<205200000000000000000 by linarith)
    | @cons x2 z2 x3 final c f k2 d2 starts2 _ hx3 hc hf ho2 he2 p2 =>
      have pair := pairSoundnessFull ha hb small ho1 he1 ho2
      have all2 : ∀ x ∈ starts2, 2000 ≤ x := by
        intro x hx
        exact all1 x (by simp [hx])
      have lower3 := headLower p2 all2 last
      have H2 := heightStepPlain lower2 hb ho1 he1
      have H3 := heightStepPlain lower3 hf ho2 he2
      have pairR : ((a:ℝ)+c) ≤ 84 := by exact_mod_cast pair
      cases p2 with
      | nil => omega
      | @cons x3 z3 x4 final e g k3 d3 starts3 _ hx4 he hg ho3 he3 p3 =>
        have upperE := oddRunHeight ho3
        have lim : (e:ℝ)<126 := by linarith only [H1,H2,H3,pairR,upperE]
        have limN : e < 126 := by exact_mod_cast lim
        have all3 : ∀ x ∈ starts3, 2000 ≤ x := by
          intro x hx
          exact all2 x (by simp [hx])
        have lower4 := headLower p3 all3 last
        have H4 := heightEvenOddBundle logTwoHalf logThreeRatio lower4 ho3 he3
        cases p3 with
        | nil => omega
        | @cons x4 z4 x5 final h j k4 d4 starts4 _ hx5 hh hj ho4 he4 p4 =>
          have all4 : ∀ x ∈ starts4, 2000 ≤ x := by
            intro x hx
            exact all3 x (by simp [hx])
          have lower5 := headLower p4 all4 last
          have l3 : (x4::starts4).length ≤ 90 := by
            simp only [List.length_cons] at count ⊢
            omega
          have l4 : starts4.length ≤ 89 := by
            simp only [List.length_cons] at l3
            omega
          have p3 : BlocksCore x4 final (h+j+k4) (h+d4) (x4::starts4) :=
            .cons hx4 hx5 hh hj ho4 he4 p4
          by_cases heavy : 46000+1000*(b+f) ≤ 585*(a+c+e)
          · obtain ⟨D3, fourth⟩ := weightedRunsBound ho1 he1 ho2 he2 ho3 he3 ho4
                ha hb hc hf he hg hh small heavy
            have H5 := heightStepPlain lower5 hj ho4 he4
            have H4' := heightStepPlain lower4 hg ho3 he3
            have D4 : (a:ℝ)+c+e+h ≤ 87 := by exact_mod_cast (show a+c+e+h≤87 by omega)
            have H5cap : height x5 < 127 := by linarith only [H1,H2,H3,H4',H5,D4]
            have bd := segmentBudget p4 logTwoHalf logThreeRatio all4 last
            have gg := geoMono (317/200:ℝ) (by norm_num) l4
            have gn := geoNonneg (317/200:ℝ) (by norm_num) starts4.length
            have prod := mul_le_mul_of_nonneg_right H5cap.le gn
            have gprod := mul_le_mul_of_nonneg_left gg (show (0:ℝ)≤127 by norm_num)
            have : (a:ℝ)+c+e+h+d4 < 205200000000000000000 := by
              linarith only [D4,bd,prod,gprod,exceptionalNumeric]
            have castBack : a+c+e+h+d4 < 205200000000000000000 := by exact_mod_cast this
            simpa only [Nat.add_assoc] using castBack
          · have w : (117/200:ℝ)*((a:ℝ)+c+e)-b-f < 46 := by
              have hn : 585*(a+c+e) < 46000+1000*(b+f) := by omega
              have hr : (585:ℝ)*((a:ℝ)+c+e)<46000+1000*((b:ℝ)+f) := by exact_mod_cast hn
              linarith
            have H2' := heightEvenOddBundle logTwoHalf logThreeRatio lower2 ho1 he1
            have H3' := heightEvenOddBundle logTwoHalf logThreeRatio lower3 ho2 he2
            have gR : (1:ℝ) ≤ g := by exact_mod_cast hg
            have H4cap : height x4 < 121003/1000 := by
              linarith only [H1,H2',H3',H4,w,gR]
            have bd := weightedSegmentBudget p3 logTwoHalf logThreeRatio all3 last
            have gg := geoMono (317/200:ℝ) (by norm_num) l3
            have gn := geoNonneg (317/200:ℝ) (by norm_num) (x4::starts4).length
            have prod := mul_le_mul_of_nonneg_right
              (show height x4-17/10 ≤ 119303/1000 by linarith) gn
            have gprod := mul_le_mul_of_nonneg_left gg (show (0:ℝ)≤119303/1000 by norm_num)
            have len : ((x4::starts4).length:ℝ) ≤ 90 := by exact_mod_cast l3
            have D3 : (a:ℝ)+c+e ≤ 210 := by exact_mod_cast (show a+c+e≤210 by omega)
            push_cast at bd
            have : (a:ℝ)+c+e+h+d4 < 205200000000000000000 := by
              linarith only [D3,bd,prod,gprod,len,normalNumeric]
            have castBack : a+c+e+h+d4 < 205200000000000000000 := by exact_mod_cast this
            simpa only [Nat.add_assoc] using castBack

end Terras93
