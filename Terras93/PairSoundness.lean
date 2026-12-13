import Terras93.Local

namespace Terras93

private def pairInverse (x : Nat) : Nat := Id.run do
  let m := 2 ^ (512 : Nat)
  let mut y := 1
  for _ in [:9] do y := (y * (m + 2 - (x*y) % m)) % m
  return y

private def pairCheck (a b : Nat) : Bool :=
  let m := 2 ^ (b+(85-a))
  let top := 2 ^ (76-a) - 1
  let A := 3 ^ a
  let J := 2 ^ b
  let I := pairInverse A
  if a = 0 ∨ b = 0 ∨ A*top+J-1 < m then true
  else decide (I*A % m = 1 ∧ m - (I*(J-1) % m) > top)

def pairTable : Bool :=
  (List.range 76).all fun a => (List.range 256).all (pairCheck a)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem pairTableEvaluation : pairTable = true := by decide +kernel

private theorem pairCheckPass {a b : Nat} (aBound : a < 76) (bBound : b < 256) :
    pairCheck a b = true := by
  have h := List.all_eq_true.mp pairTableEvaluation a (List.mem_range.mpr aBound)
  exact List.all_eq_true.mp h b (List.mem_range.mpr bBound)

/-- A standalone soundness theorem for the two-run checker, conditional only
on the explicit finite loop bound for the intervening even run. -/
theorem pairSoundness {a b c x p y q : Nat}
    (ha : 0 < a) (hb : 0 < b) (hbMax : b < 256) (hx : x+1 < 2^76)
    (r1 : AuditLocal.run 1 a x p) (r2 : AuditLocal.run 0 b p y)
    (r3 : AuditLocal.run 1 c y q) :
    a+c ≤ 84 := by
  by_cases yes : a+c ≤ 84
  · exact yes
  have big : 84 < a+c := by omega
  exfalso
  obtain ⟨u, hu, he, hp⟩ := AuditLocal.odd_factor r1
  obtain ⟨v, _, hy, _⟩ := AuditLocal.odd_factor r3
  obtain ⟨haMax, huTop⟩ := AuditLocal.dyadic_bound he hu hx
  have pair := AuditLocal.pair_relation hp r2 hy
  let m := 2 ^ (b+(85-a))
  let top := 2 ^ (76-a) - 1
  let A := 3 ^ a
  let J := 2 ^ b
  let I := pairInverse A
  have hpDvd : m ∣ A*u + (J-1) := by
    rw [pair]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) (Nat.dvd_mul_right _ _)
  have huM : u < m := Nat.lt_of_lt_of_le huTop
    (Nat.pow_le_pow_right (by decide) (by omega))
  have huLe : u ≤ top := by dsimp [top]; omega
  have hpos : 0 < A*u+(J-1) := by
    have hA : 0 < A := Nat.pow_pos (by decide)
    have := Nat.mul_pos hA hu
    omega
  have hJ : 0 < J := Nat.pow_pos (by decide)
  have hMax : A*u+(J-1) ≤ A*top+J-1 := by
    have hL := Nat.mul_le_mul_left A huLe
    omega
  have guard : ¬ A*top+J-1 < m := by
    intro hlo
    have := Nat.le_of_dvd hpos hpDvd
    omega
  have ok := pairCheckPass haMax hbMax
  change (if a = 0 ∨ b = 0 ∨ A*top+J-1 < m then true
    else decide (I*A % m = 1 ∧ m - (I*(J-1) % m) > top)) = true at ok
  rw [if_neg (by omega)] at ok
  obtain ⟨hi, hinv⟩ := decide_eq_true_eq.mp ok
  have heq := AuditLocal.recover hu huM hi hpDvd
  omega

/-- The finite b-loop covers every candidate that has a nonempty second odd run. -/
theorem pairEvenBound {a b c x p y q : Nat} (hc : 0 < c) (hx : x+1 < 2^76)
    (r1 : AuditLocal.run 1 a x p) (r2 : AuditLocal.run 0 b p y)
    (r3 : AuditLocal.run 1 c y q) :
    b < 151 := by
  obtain ⟨u, hu, he, hp⟩ := AuditLocal.odd_factor r1
  obtain ⟨v, hv, hy, _⟩ := AuditLocal.odd_factor r3
  obtain ⟨ha, huTop⟩ := AuditLocal.dyadic_bound he hu hx
  have pair := AuditLocal.pair_relation hp r2 hy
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
  have up : 3^a * u < 2^151 := calc
    3^a * u ≤ 2^(2*a)*u := Nat.mul_le_mul_right _ hA
    _ < 2^(2*a)*2^(76-a) := Nat.mul_lt_mul_of_pos_left huTop hpos
    _ = 2^(2*a+(76-a)) := (Nat.pow_add ..).symm
    _ ≤ 2^151 := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.lt_of_not_ge
  intro bb
  have low : 2^151 ≤ 2^b := Nat.pow_le_pow_right (by decide) bb
  rw [← pair] at lo
  omega

theorem pairSoundnessFull {a b c x p y q : Nat}
    (ha : 0 < a) (hb : 0 < b) (hx : x+1 < 2^76)
    (r1 : AuditLocal.run 1 a x p) (r2 : AuditLocal.run 0 b p y)
    (r3 : AuditLocal.run 1 c y q) :
    a+c ≤ 84 := by
  by_cases hc : 0 < c
  · have hh := pairEvenBound hc hx r1 r2 r3
    exact pairSoundness ha hb (by omega) hx r1 r2 r3
  · obtain ⟨u, hu, he, _⟩ := AuditLocal.odd_factor r1
    have hh := (AuditLocal.dyadic_bound he hu hx).1
    omega

end Terras93
