import Std

/-!
Exact local arithmetic for the shortcut Collatz map.
The run lengths below refer to the parity of the *input* at each step.
-/
namespace AuditLocal

def shortcut (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3*x + 1) / 2

/-- A path from x to z with exactly k steps whose input parity is p.
    Zero-length paths are permitted. -/
def run (p : Nat) : Nat → Nat → Nat → Prop
  | 0, x, z => x = z
  | k + 1, x, z => x % 2 = p ∧ run p k (shortcut x) z

theorem even_scale {b x z : Nat} (h : run 0 b x z) : x = 2^b * z := by
  induction b generalizing x with
  | zero => simpa [run] using h
  | succ b ih =>
    obtain ⟨hx, htail⟩ := h
    have hs : x = 2 * shortcut x := by simp [shortcut, hx]; omega
    rw [hs, ih htail, Nat.pow_succ]
    ac_rfl

theorem odd_scale {a x z : Nat} (h : run 1 a x z) :
    3^a * (x+1) = 2^a * (z+1) := by
  induction a generalizing x with
  | zero => simp [run] at h; simp [h]
  | succ a ih =>
    obtain ⟨hx, htail⟩ := h
    have hs : 3 * (x+1) = 2 * (shortcut x+1) := by simp [shortcut, hx]; omega
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, hs]
    calc
      _ = 2 * (3^a * (shortcut x + 1)) := by ac_rfl
      _ = _ := by rw [ih htail]; ac_rfl

theorem odd_factor {a x z : Nat} (h : run 1 a x z) :
    ∃ u : Nat, 0 < u ∧ x+1 = 2^a * u ∧ z+1 = 3^a * u := by
  have hh := odd_scale h
  have cop : Nat.Coprime (2^a) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left a).pow_right a
  obtain ⟨u, hu⟩ := cop.dvd_of_dvd_mul_left (n := x+1) ⟨z+1, hh⟩
  refine ⟨u, ?_, hu, ?_⟩
  · cases u with
    | zero => simp at hu
    | succ => omega
  · apply Nat.mul_left_cancel (Nat.pow_pos (by decide : 0 < 2) (n := a))
    rw [← hh, hu]
    ac_rfl

theorem pair_relation {a b c u v p y : Nat}
    (hp : p + 1 = 3^a * u) (hb : run 0 b p y)
    (hy : y + 1 = 2^c * v) :
    3^a * u + (2^b - 1) = 2^(b+c) * v := by
  have hpos : 0 < 2^b := Nat.pow_pos (by decide)
  rw [Nat.pow_add, Nat.mul_assoc, ← hy, Nat.mul_add, Nat.mul_one, ← even_scale hb]
  omega

theorem triple_relation {a b c f e u v w : Nat}
    (h₁ : 3^a * u + (2^b - 1) = 2^(b+c) * v)
    (h₂ : 3^c * v + (2^f - 1) = 2^(f+e) * w) :
    3^(a+c) * u + 3^c * (2^b - 1) + 2^(b+c) * (2^f - 1) =
      2^(b+c+f+e) * w := by
  calc
    _ = 3^c * (3^a * u + (2^b - 1)) + 2^(b+c) * (2^f - 1) := by
      rw [Nat.pow_add 3, Nat.mul_add (3^c)]
      ac_rfl
    _ = 2^(b+c) * (3^c * v + (2^f - 1)) := by
      rw [h₁, Nat.mul_add (2^(b+c))]
      ac_rfl
    _ = _ := by
      rw [h₂, Nat.add_assoc (b+c) f e, Nat.pow_add 2 (b+c)]
      ac_rfl

/-- The sieve only needs a lower bound R for the third odd run. -/
theorem triple_congruence {a b c f e R x p y q z t : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y)
    (h₃ : run 1 c y q) (h₄ : run 0 f q z)
    (h₅ : run 1 e z t) (hr : R ≤ e) :
    ∃ u : Nat, 0 < u ∧ x + 1 = 2^a * u ∧
      2^(b+c+f+R) ∣ 3^(a+c) * u +
        (3^c * (2^b - 1) + 2^(b+c) * (2^f - 1)) := by
  obtain ⟨u, hu, hx, hp⟩ := odd_factor h₁
  obtain ⟨v, _, hy, hq⟩ := odd_factor h₃
  obtain ⟨w, _, hz, _⟩ := odd_factor h₅
  have eq := triple_relation (pair_relation hp h₂ hy) (pair_relation hq h₄ hz)
  refine ⟨u, hu, hx, ?_⟩
  rw [← Nat.add_assoc, eq]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.add_le_add_left hr _))
    (Nat.dvd_mul_right _ _)

/-- A checked inverse modulo m recovers the only possible u in (0,m). -/
theorem recover {A K I m u : Nat} (hp : 0 < u) (hs : u < m)
    (hi : I * A % m = 1) (hd : m ∣ A*u + K) :
    u = m - (I*K % m) := by
  have hm : 0 < m := by omega
  have hv : (I*A*u) % m = u := by
    rw [Nat.mul_mod, hi, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hs]
  have h0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hd (Nat.dvd_mul_left _ I))
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_mod, hv] at h0
  have hk := Nat.mod_lt (I*K) hm
  by_cases h : u + I*K % m < m
  · rw [Nat.mod_eq_of_lt h] at h0
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0
    omega

theorem dyadic_bound {x u H a : Nat} (hx : x+1 = 2^a * u)
    (hu : 0 < u) (hb : x+1 < 2^H) :
    a < H ∧ u < 2^(H-a) := by
  rw [hx] at hb
  have ha : a < H := by
    by_cases hh : H ≤ a
    · have := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
        (Nat.le_mul_of_pos_right (2^a) hu)
      omega
    · omega
  refine ⟨ha, Nat.lt_of_mul_lt_mul_left (a := 2^a) ?_⟩
  rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt ha)]
  exact hb

/-- Soundness of the triple candidate formula for an actual bounded orbit.
    The congruence is tested on the third run truncated to R. -/
theorem triple_candidate {a b c f e R x p y q z t H I : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y)
    (h₃ : run 1 c y q) (h₄ : run 0 f q z)
    (h₅ : run 1 e z t) (hr : R ≤ e)
    (hb : x+1 < 2^H) (hm : H ≤ a+b+c+f+R)
    (hi : I * 3^(a+c) % 2^(b+c+f+R) = 1) :
    let m := 2^(b+c+f+R)
    let K := 3^c * (2^b - 1) + 2^(b+c) * (2^f - 1)
    let u := m - (I*K % m)
    a < H ∧ 0 < u ∧ u < 2^(H-a) ∧ x + 1 = 2^a * u := by
  obtain ⟨u, hu, hx, hd⟩ := triple_congruence h₁ h₂ h₃ h₄ h₅ hr
  obtain ⟨ha, hsmall⟩ := dyadic_bound hx hu hb
  have hs : u < 2^(b+c+f+R) := Nat.lt_of_lt_of_le hsmall
    (Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only
  rw [← recover hu hs hi hd]
  exact ⟨ha, hu, hsmall, hx⟩

/-- A positive affine segment descends precisely when the linear deficit
    dominates its additive correction. -/
theorem affine_descent_iff {x y P Q B : Nat} (hq : 0 < Q)
    (hp : P ≤ Q) (he : Q*y = P*x+B) :
    y < x ↔ B < (Q-P)*x := by
  rw [← Nat.mul_lt_mul_left hq, he, Nat.sub_mul]
  have := Nat.mul_le_mul_right x hp
  omega

end AuditLocal
