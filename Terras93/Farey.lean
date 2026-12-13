import Std

namespace Terras93

/-- Exact signed coordinates in an adjacent rational basis.
The lower endpoint is p/q, the upper endpoint is P/Q. -/
theorem fareyIdentity (p q P Q k d : Int) (hdet : P*q - p*Q = 1) :
    (q*k - p*d)*P - (Q*k - P*d)*p = k ∧
    (q*k - p*d)*Q - (Q*k - P*d)*q = d := by
  constructor
  · calc
      _ = (P*q - p*Q)*k := by grind
      _ = k := by rw [hdet, Int.one_mul]
  · calc
      _ = (P*q - p*Q)*d := by grind
      _ = d := by rw [hdet, Int.one_mul]

/-- Being below the mediant denominator forces the second coordinate
in the *subtractive* basis to be nonnegative, not nonpositive. -/
theorem fareyLattice (p q P Q k d : Int) (hdet : P*q - p*Q = 1)
    (hq : 0 < q) (hQ : 0 < Q) (hcap : d < Q + q) (hu : 0 < q*k - p*d) :
    1 ≤ q*k - p*d ∧ 0 ≤ Q*k - P*d := by
  have hd := (fareyIdentity p q P Q k d hdet).2
  have hu1 : 1 ≤ q*k - p*d := by omega
  refine ⟨hu1, ?_⟩
  have h1 := Int.mul_le_mul_of_nonneg_right hu1 (Int.le_of_lt hQ)
  rw [Int.one_mul] at h1
  by_cases hv : 0 ≤ Q*k - P*d
  · exact hv
  · have h2 := Int.mul_le_mul_of_nonneg_right
      (show Q*k - P*d ≤ -1 by omega) (Int.le_of_lt hq)
    rw [Int.neg_one_mul] at h2
    omega

open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

/-- X and Y may be the two logarithms or any common positive multiple. -/
theorem fareyLowerIdentity (p q k d : Int) (X Y : R) :
    (q:R)*(k*X-d*Y) + d*(q*Y-p*X) = ((q*k-p*d : Int) : R)*X := by
  simp only [Ring.intCast_sub, Ring.intCast_mul]
  grind

/-- Λ = u E + v e, with v = Q k − P d in the subtractive convention. -/
theorem fareyGapIdentity (p q P Q k d : Int) (X Y : R) (hdet : P*q-p*Q=1) :
    (k:R)*X-d*Y = ((q*k-p*d : Int) : R)*(P*X-Q*Y) +
      ((Q*k-P*d : Int) : R)*(q*Y-p*X) := by
  obtain ⟨hk, hd⟩ := fareyIdentity p q P Q k d hdet
  calc
    _ = (((q*k-p*d)*P - (Q*k-P*d)*p : Int) : R)*X -
        (((q*k-p*d)*Q - (Q*k-P*d)*q : Int) : R)*Y := by rw [hk, hd]
    _ = _ := by simp only [Ring.intCast_sub, Ring.intCast_mul]; grind

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem fareyFirstCoordinate (p q k d : Int) (X Y : R)
    (hq : 0 < q) (hd : 0 ≤ d) (hX : 0 < X)
    (hlo : 0 < (q:R)*Y-p*X) (hgap : 0 < (k:R)*X-d*Y) :
    0 < q*k-p*d := by
  have h1 := OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos (R := R) q hq) hgap
  have h2 := OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg (R := R) d hd)
    (Std.le_of_lt hlo)
  by_cases hu : 0 < q*k-p*d
  · exact hu
  · have h3 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (OrderedRing.nonpos_intCast_of_nonpos (R := R) (q*k-p*d) (by omega)) (Std.le_of_lt hX)
    rw [← fareyLowerIdentity p q k d X Y] at h3
    grind

private theorem oneLeCast (u : Int) (hu : 0 < u) : (1:R) ≤ u := by
  have h := OrderedRing.nonneg_intCast_of_nonneg (R := R) (u-1) (by omega)
  rw [Ring.intCast_sub, Ring.intCast_one] at h
  grind

/-- Single lower convergent estimate for the preliminary lower bound on d. -/
theorem fareyLowerBound (p q k d : Int) (X Y : R)
    (hq : 0 < q) (hd : 0 ≤ d) (hX : 0 < X)
    (hlo : 0 < (q:R)*Y-p*X) (hgap : 0 < (k:R)*X-d*Y) :
    X ≤ (q:R)*(k*X-d*Y) + d*(q*Y-p*X) := by
  rw [fareyLowerIdentity]
  have hu := fareyFirstCoordinate p q k d X Y hq hd hX hlo hgap
  have h := OrderedRing.mul_le_mul_of_nonneg_right (oneLeCast (R := R) _ hu) (Std.le_of_lt hX)
  rwa [Semiring.one_mul] at h

/-- The adjacent-bracket gap estimate. No numerical log bounds are assumed
except the supplied signs. The cap must be strict. -/
theorem fareyGap (p q P Q k d : Int) (X Y : R) (hdet : P*q-p*Q=1)
    (hq : 0 < q) (hQ : 0 < Q) (hd : 0 ≤ d) (hcap : d < Q+q) (hX : 0 < X)
    (hlo : 0 < (q:R)*Y-p*X) (hhi : 0 < (P:R)*X-Q*Y) (hgap : 0 < (k:R)*X-d*Y) :
    (P:R)*X-Q*Y ≤ (k:R)*X-d*Y := by
  have hu := fareyFirstCoordinate p q k d X Y hq hd hX hlo hgap
  have hv := (fareyLattice p q P Q k d hdet hq hQ hcap hu).2
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (oneLeCast (R := R) _ hu) (Std.le_of_lt hhi)
  rw [Semiring.one_mul] at h1
  have h2 := OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg (R := R) _ hv)
    (Std.le_of_lt hlo)
  rw [fareyGapIdentity p q P Q k d X Y hdet]
  grind

/-- Natural-number interface, in the order (upper, lower) used by
the table in Arithmetic.lean. The determinant is subtraction-free. -/
theorem fareyGapNat (P Q p q k d : Nat) (X Y : R) (hdet : P*q=p*Q+1)
    (hQ : 0 < Q) (hq : 0 < q) (hcap : d < Q+q) (hX : 0 < X)
    (hlo : 0 < (q:R)*Y-p*X) (hhi : 0 < (P:R)*X-Q*Y) (hgap : 0 < (k:R)*X-d*Y) :
    (P:R)*X-Q*Y ≤ (k:R)*X-d*Y := by
  have det : (P:Int)*q-(p:Int)*Q=1 := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, hdet]
    omega
  have cap : (d:Int) < (Q:Int)+q := by omega
  have gap := fareyGap p q P Q k d X Y det (by omega) (by omega) (by omega) cap hX
  simp only [Ring.intCast_natCast] at gap
  exact gap hlo hhi hgap

private theorem fareyCastLT {a b : Nat} (h : a < b) : (a:R) < (b:R) := by
  have hi := OrderedRing.pos_intCast_of_pos (R := R) ((b:Int)-a) (by omega)
  rw [Ring.intCast_sub, Ring.intCast_natCast, Ring.intCast_natCast] at hi
  grind

/-- Consume the numerical guards of a row. A, B are the two scaled logarithms,
C is 1000 times the record seed and T is fence times the common scale.
All inequalities in the guards are on natural numbers. -/
theorem fareyGuard (P Q p q k d l2 u2 l3 u3 C T : Nat) (A B : R)
    (hdet : P*q=p*Q+1) (hQ : 0 < Q) (hq : 0 < q) (hcap : d < Q+q)
    (hlo : p*u2 < q*l3) (hhi : C*Q*u3 + T < C*P*l2)
    (hA : 0 < A) (ha : (l2:R) ≤ A) (ha' : A ≤ (u2:R))
    (hb : (l3:R) ≤ B) (hb' : B ≤ (u3:R)) (hgap : 0 < (k:R)*A-d*B) :
    (T:R) < (C:R)*((k:R)*A-d*B) := by
  have hlower : 0 < (q:R)*B-p*A := by
    have h := fareyCastLT (R := R) hlo
    simp only [Semiring.natCast_mul] at h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left ha'
      (OrderedRing.natCast_nonneg (R := R) (a := p))
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hb
      (OrderedRing.natCast_nonneg (R := R) (a := q))
    grind
  have hbound : (T:R) < (C:R)*((P:R)*A-Q*B) := by
    have h := fareyCastLT (R := R) hhi
    simp only [Semiring.natCast_add, Semiring.natCast_mul] at h
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left ha
      (OrderedRing.natCast_nonneg (R := R) (a := C*P))
    have h2 := OrderedRing.mul_le_mul_of_nonneg_left hb'
      (OrderedRing.natCast_nonneg (R := R) (a := C*Q))
    simp only [Semiring.natCast_mul] at h1 h2
    have heq : (C:R)*((P:R)*A-Q*B) = (C:R)*P*A-(C:R)*Q*B := by grind
    rw [heq]
    grind
  have hupper : 0 < (P:R)*A-Q*B := by
    have h0 := OrderedRing.natCast_nonneg (R := R) (a := T)
    by_cases hh : (P:R)*A-Q*B ≤ 0
    · have hn := OrderedRing.mul_nonpos_of_nonneg_of_nonpos
        (OrderedRing.natCast_nonneg (R := R) (a := C)) hh
      grind
    · grind
  have h := fareyGapNat P Q p q k d A B hdet hQ hq hcap hA hlower hupper hgap
  exact Std.lt_of_lt_of_le hbound
    (OrderedRing.mul_le_mul_of_nonneg_left h OrderedRing.natCast_nonneg)

end Terras93
