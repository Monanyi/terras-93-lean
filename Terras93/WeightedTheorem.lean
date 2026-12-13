import Terras93.TripleSoundness
import Terras93.WeightedWitness

namespace Terras93

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem weightedTableEval :
    AuditLocal.tripleChecks (concreteTriple AuditLocal.testWitness) = true := by
  native_decide

/-- All small, heavily weighted three-run prefixes of actual trajectories
fit the numerical run caps. This theorem uses the compiled finite table,
whose domain coverage and whose witness soundness are separately proved. -/
theorem weightedRunsBound {a b c f e g h x p y q z t r s : Nat}
    (h₁ : AuditLocal.run 1 a x p) (h₂ : AuditLocal.run 0 b p y)
    (h₃ : AuditLocal.run 1 c y q) (h₄ : AuditLocal.run 0 f q z)
    (h₅ : AuditLocal.run 1 e z t) (h₆ : AuditLocal.run 0 g t r)
    (h₇ : AuditLocal.run 1 h r s)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (he : 1 ≤ e)
    (hg : 1 ≤ g) (hh : 1 ≤ h)
    (small : x+1 < 2^76) (weight : 46000 + 1000*(b+f) ≤ 585*(a+c+e)) :
    a+c+e ≤ 85 ∧ h ≤ 2 := by
  obtain ⟨u,_,hx,evaluate⟩ := genuineWitness weightedTableEval h₁ h₂ h₃ h₄ h₅
    ha hb hc hf he small weight
  exact AuditLocal.testWitness_sound h₁ h₂ h₃ h₄ h₅ h₆ h₇ hf hg hh hx evaluate

end Terras93
