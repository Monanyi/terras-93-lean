import Terras93.SearchCoverage

namespace Terras93

def concreteTriple (witness : Nat → Nat → Nat → Nat → Nat → Bool)
    (a b c f : Nat) : Bool :=
  let r := AuditLocal.cutoff a b c f
  let m := 2 ^ (b+c+f+r)
  let A := 3 ^ (a+c)
  let I := AuditLocal.pairInverse (a+c)
  let K := 3^c*(2^b-1)+2^(b+c)*(2^f-1)
  if I*A % m != 1 then false else
    let u := m-(I*K % m)
    if u > AuditLocal.umax a then true else witness a b c f u

/-- The pure triple checker cannot skip the unique candidate of a genuine
weighted three-run prefix. -/
theorem genuineWitness {witness : Nat → Nat → Nat → Nat → Nat → Bool}
    (checked : AuditLocal.tripleChecks (concreteTriple witness) = true)
    {a b c f e x p y q z t : Nat}
    (h₁ : AuditLocal.run 1 a x p) (h₂ : AuditLocal.run 0 b p y)
    (h₃ : AuditLocal.run 1 c y q) (h₄ : AuditLocal.run 0 f q z)
    (h₅ : AuditLocal.run 1 e z t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (he : 1 ≤ e)
    (small : x+1 < 2^76) (weight : 46000 + 1000*(b+f) ≤ 585*(a+c+e)) :
    ∃ u : Nat, 0 < u ∧ x+1 = 2^a*u ∧ witness a b c f u = true := by
  obtain ⟨active, _, _, _⟩ := AuditLocal.weightedCoverage checked h₁ h₂ h₃ h₄ h₅
    ha hb hc hf he small weight
  let r := AuditLocal.cutoff a b c f
  let m := 2 ^ (b+c+f+r)
  let A := 3 ^ (a+c)
  let I := AuditLocal.pairInverse (a+c)
  let K := 3^c*(2^b-1)+2^(b+c)*(2^f-1)
  let u := m-(I*K % m)
  change (if I*A % m != 1 then false else
    if u > AuditLocal.umax a then true else witness a b c f u) = true at active
  have inv : I*A % m = 1 := by
    by_cases h : I*A % m = 1
    · exact h
    · simp [h] at active
  have hr : r ≤ e := (AuditLocal.cutoff_iff he).mpr weight
  have rpos : 1 ≤ r := by unfold r AuditLocal.cutoff; omega
  have rwgt := (AuditLocal.cutoff_iff (e := r) rpos).mp (show r ≤ r from Nat.le_refl r)
  have hm : 76 ≤ a+b+c+f+r := by omega
  obtain ⟨_,hu,htop,hx⟩ := AuditLocal.triple_candidate h₁ h₂ h₃ h₄ h₅ hr small hm inv
  change 0 < u at hu
  change u < 2^(76-a) at htop
  change x+1 = 2^a*u at hx
  have leTop : ¬u > AuditLocal.umax a := by unfold AuditLocal.umax; omega
  refine ⟨u,hu,hx,?_⟩
  simpa [inv, leTop] using active

end Terras93
