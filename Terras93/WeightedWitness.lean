import Terras93.Local

namespace AuditLocal

/-- The gcd/log computations merely propose exponents; the equations in
    certifyWitness check them before they are used. -/
def guessTwo (n : Nat) : Nat := Nat.log2 (Nat.gcd n (2^512))

def certifyWitness (a c Z E G : Nat) : Bool :=
  let w := Z / 2^E
  let t := 3^E * w - 1
  let r := t / 2^G
  decide (a+c+E ≤ 85) && decide (Z = 2^E * w) && decide (w % 2 = 1) &&
    decide (t = 2^G * r) && decide (r % 2 = 1) && decide ((r+1) % 8 ≠ 0)

/-- Test a positive candidate for a pair of complete odd/even runs.
    An even quotient v cannot begin the next even run at the indicated step. -/
def testWitness (a b c f u : Nat) : Bool :=
  let v := (3^a * u + 2^b - 1) / (2^b * 2^c)
  if v % 2 = 0 then true else
    let Z := (3^c * v + 2^f - 1) / 2^f
    let E := guessTwo Z
    let G := guessTwo (3^E * (Z / 2^E) - 1)
    certifyWitness a c Z E G

theorem input_parity {p k x z : Nat} (h : run p k x z) (hk : 1 ≤ k) :
    x % 2 = p := by
  cases k with
  | zero => omega
  | succ k => exact h.1

theorem odd_cofactor {k v t : Nat} (hs : t+1 = 3^k * v) (ht : t % 2 = 0) :
    v % 2 = 1 := by
  by_cases hv : v % 2 = 0
  · have : (3^k * v) % 2 = 0 := by rw [Nat.mul_mod, hv]; simp
    rw [← hs] at this
    omega
  · omega

theorem factor_le {d e u : Nat} (hd : 2^d ∣ 2^e * u) (hu : u % 2 = 1) : d ≤ e := by
  by_cases h : e + 1 ≤ d
  · have hd' := Nat.dvd_trans (Nat.pow_dvd_pow 2 h) hd
    rw [Nat.pow_succ] at hd'
    have := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) hd')
    omega
  · omega

theorem factors_unique {d e u v : Nat} (eq : 2^d * u = 2^e * v)
    (hu : u % 2 = 1) (hv : v % 2 = 1) : d = e ∧ u = v := by
  have h₁ := factor_le (d := d) (by rw [← eq]; exact Nat.dvd_mul_right _ _) hv
  have h₂ := factor_le (d := e) (by rw [eq]; exact Nat.dvd_mul_right _ _) hu
  have h := Nat.le_antisymm h₁ h₂
  rw [h] at eq
  exact ⟨h, Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2)) eq⟩

/-- The checker is sound for arbitrary guessed exponents E and G.
    The fourth odd run need not be maximal. -/
theorem certifyWitness_sound {a c e g h z t r s E G : Nat}
    (h₅ : run 1 e z t) (h₆ : run 0 g t r) (h₇ : run 1 h r s)
    (hg : 1 ≤ g) (hh : 1 ≤ h)
    (ok : certifyWitness a c (z+1) E G = true) :
    a+c+e ≤ 85 ∧ h ≤ 2 := by
  obtain ⟨w, _, hz, ht⟩ := odd_factor h₅
  have hw := odd_cofactor ht (input_parity h₆ hg)
  have hr := input_parity h₇ hh
  simp only [certifyWitness, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hb, hZ⟩, hW⟩, hT⟩, hR⟩, h8⟩ := ok
  obtain ⟨heq, hwq⟩ := factors_unique (hz.symm.trans hZ) hw hW
  rw [← heq] at hb
  have hT' : 3^E * ((z+1)/2^E) - 1 = t := by
    rw [← hwq, ← heq, ← ht, Nat.add_sub_cancel]
  rw [hT'] at hT hR h8
  obtain ⟨_, hrq⟩ := factors_unique ((even_scale h₆).symm.trans hT) hr hR
  rw [← hrq] at h8
  refine ⟨hb, ?_⟩
  by_cases h3 : 3 ≤ h
  · obtain ⟨u, _, hu, _⟩ := odd_factor h₇
    have hd : 8 ∣ r+1 := by
      rw [hu]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h3) (Nat.dvd_mul_right _ _)
    exact False.elim (h8 (Nat.mod_eq_zero_of_dvd hd))
  · omega

/-- Bridge from the concrete residue witness to the weighted conclusion on
    a genuine shortcut path. The input factor u comes from triple_candidate. -/
theorem testWitness_sound {a b c f e g h x p y q z t r s u : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y)
    (h₃ : run 1 c y q) (h₄ : run 0 f q z)
    (h₅ : run 1 e z t) (h₆ : run 0 g t r) (h₇ : run 1 h r s)
    (hf : 1 ≤ f) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hx : x+1 = 2^a * u) (ok : testWitness a b c f u = true) :
    a+c+e ≤ 85 ∧ h ≤ 2 := by
  obtain ⟨u', _, hx', hp⟩ := odd_factor h₁
  have hu : u' = u := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2))
    (hx'.symm.trans hx)
  rw [hu] at hp
  obtain ⟨v, _, hy, hq⟩ := odd_factor h₃
  have hv := odd_cofactor hq (input_parity h₄ hf)
  have hcalc : (3^a * u + 2^b - 1) / (2^b * 2^c) = v := by
    have hpos : 1 ≤ 2^b := Nat.pow_pos (by decide)
    rw [Nat.add_sub_assoc hpos, pair_relation hp h₂ hy, Nat.pow_add]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (by decide)))
  have hz : (3^c * v + 2^f - 1) / 2^f = z+1 := by
    have eq : 3^c * v + 2^f - 1 = 2^f * (z+1) := by
      rw [← hq, even_scale h₄, Nat.mul_add, Nat.mul_one, Nat.add_right_comm,
        Nat.add_sub_cancel]
    rw [eq]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))
  simp only [testWitness, hcalc, hv, Nat.one_ne_zero, if_false, hz] at ok
  exact certifyWitness_sound h₅ h₆ h₇ hg hh ok

end AuditLocal
