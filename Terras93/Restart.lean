import Mathlib.Tactic

namespace Terras93

def geoReal (A : ℝ) : Nat → ℝ
  | 0 => 0
  | t+1 => 1 + A*geoReal A t

theorem geoNonneg (A : ℝ) (hA : 0 ≤ A) (t : Nat) : 0 ≤ geoReal A t := by
  induction t with
  | zero => simp [geoReal]
  | succ t ih =>
    rw [geoReal]
    positivity

theorem geoAdd (A : ℝ) (n m : Nat) :
    geoReal A (n+m) = geoReal A n + A^n * geoReal A m := by
  induction n with
  | zero => simp [geoReal]
  | succ n ih =>
    rw [Nat.succ_add, geoReal, ih, geoReal, pow_succ]
    ring

theorem geoSuper (A : ℝ) (hA : 1 ≤ A) (n m : Nat) :
    geoReal A n + geoReal A m ≤ geoReal A (n+m) := by
  rw [geoAdd]
  apply add_le_add_right
  apply le_mul_of_one_le_left (geoNonneg A (by linarith) m)
  exact one_le_pow₀ hA

theorem geoMono (A : ℝ) (hA : 1 ≤ A) : Monotone (geoReal A) := by
  intro n m h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [geoAdd]
  have h0 := geoNonneg A (by linarith) k
  nlinarith [pow_nonneg (by linarith : 0 ≤ A) n]

def stepsSum : List Nat → Nat := List.sum

private theorem geoSumSuper (A : ℝ) (hA : 1 ≤ A) (ns : List Nat) :
    (ns.map (geoReal A)).sum ≤ geoReal A ns.sum := by
  induction ns with
  | nil => simp [geoReal]
  | cons n ns ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (add_le_add_right ih _) (geoSuper A hA _ _)

private theorem segmentSizeIdentity (ns : List Nat) (pos : ∀ t ∈ ns, 0 < t) :
    ns.sum = ns.length+(ns.map fun t => t-1).sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h := pos n (by simp)
    have q := ih fun t ht => pos t (by simp [ht])
    simp only [List.sum_cons, List.map_cons, List.length_cons]
    omega

/-- Give every segment one run, then concentrate all extra runs in one segment. -/
theorem geoRestart (A : ℝ) (hA : 1 ≤ A) {ns : List Nat} (nonempty : ns ≠ [])
    (pos : ∀ t ∈ ns, 0 < t) :
    (ns.map (geoReal A)).sum ≤
       geoReal A (ns.sum+1-ns.length) + ((ns.length-1 : Nat):ℝ) := by
  have decomposition := segmentSizeIdentity ns pos
  have hlen : 1 ≤ ns.length := by
    cases ns with
    | nil => exact (nonempty rfl).elim
    | cons a as => simp
  have form (ts : List Nat) (hp : ∀ t ∈ ts, 0 < t) :
      (ts.map (geoReal A)).sum = (ts.length:ℝ)+A*(ts.map (fun t => geoReal A (t-1))).sum := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have ht := hp t (by simp)
      have q := ih fun a ha => hp a (by simp [ha])
      have eq : t = (t-1)+1 := by omega
      have e : geoReal A t = 1 + A*geoReal A (t-1) := by
        conv => lhs; rw [eq]
        rfl
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, q,e]
      ring
  rw [form ns pos]
  let r := (ns.map fun t => t-1).sum
  have eq : ns.sum+1-ns.length = r+1 := by dsimp [r]; omega
  rw [eq, geoReal]
  have hgeo := geoSumSuper A hA (ns.map fun t => t-1)
  rw [List.map_map] at hgeo
  have comp :
      (List.map (geoReal A ∘ fun t => t-1) ns).sum =
      (ns.map (fun t => geoReal A (t-1))).sum := rfl
  rw [comp] at hgeo
  have hb := mul_le_mul_of_nonneg_left hgeo (by linarith : 0 ≤ A)
  have count : ((ns.length-1:Nat):ℝ)+1 = (ns.length:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hlen
  change A*(List.map (fun t => geoReal A (t-1)) ns).sum ≤ A*geoReal A r at hb
  linarith

end Terras93
