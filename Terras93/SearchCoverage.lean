import Terras93.Local

namespace AuditLocal

/-- Pure arithmetic guards matching the bounded loops. -/
def umax (a : Nat) := 2^(76-a) - 1
def upperZ (a b : Nat) := 3^a * umax a + 2^b - 1
def upperV (a b c : Nat) := upperZ a b / (2^b * 2^c)
def cutoff (a b c f : Nat) := max 1 ((46000 + 1000*(b+f) + 584) / 585 - a - c)
def gateB (a b : Nat) : Bool := decide (2*2^b ≤ upperZ a b)
def gateC (a b c : Nat) : Bool := decide (upperV a b c ≠ 0)
def gateF (a b c f : Nat) : Bool :=
  decide (2^f * (2^cutoff a b c f - 1) ≤ 3^c * upperV a b c - 1)

/-- The rounded threshold is exactly the integer version of the weighted guard. -/
theorem cutoff_iff {a b c f e : Nat} (he : 1 ≤ e) :
    cutoff a b c f ≤ e ↔ 46000 + 1000*(b+f) ≤ 585*(a+c+e) := by
  unfold cutoff; omega

theorem gateB_down {a b j : Nat} (hj : j ≤ b) (h : gateB a b = true) :
    gateB a j = true := by
  simp only [gateB, decide_eq_true_eq, upperZ] at *
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  omega

theorem gateC_down {a b c j : Nat} (hj : j ≤ c) (h : gateC a b c = true) :
    gateC a b j = true := by
  simp only [gateC, decide_eq_true_eq, upperV] at *
  have hs := Nat.mul_le_mul_left (2^b) (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
  have hp : 0 < 2^b * 2^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have : upperZ a b / (2^b * 2^c) ≤ upperZ a b / (2^b * 2^j) :=
    Nat.div_le_div_left hs hp
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) this)

theorem gateF_down {a b c f j : Nat} (hj : j ≤ f) (h : gateF a b c f = true) :
    gateF a b c j = true := by
  simp only [gateF, decide_eq_true_eq] at *
  have hr : cutoff a b c j ≤ cutoff a b c f := by unfold cutoff; omega
  exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hj)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hr) 1)) h

theorem umax_le (a : Nat) : umax a ≤ 2^76 :=
  Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem gateB_bound {a b : Nat} (ha : a < 76) (h : gateB a b = true) : b < 256 := by
  simp only [gateB, decide_eq_true_eq, upperZ] at h
  have hbound : 3^a * umax a ≤ 3^75 * 2^76 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (umax_le a)
  by_cases hb : 256 ≤ b
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    omega
  · omega

theorem gateF_bound {a b c f : Nat} (hac : a+c ≤ 84)
    (hb : gateB a b = true) (hf : gateF a b c f = true) : f < 256 := by
  simp only [gateB, decide_eq_true_eq, upperZ] at hb
  simp only [gateF, decide_eq_true_eq] at hf
  have hv : upperV a b c ≤ 2 * (3^a * umax a) := by
    apply Nat.le_trans (Nat.div_le_self _ _)
    unfold upperZ
    omega
  have ht : 3^c * upperV a b c ≤ 2 * (3^84 * 2^76) := by
    calc
      _ ≤ 3^c * (2 * (3^a * umax a)) := Nat.mul_le_mul_left _ hv
      _ = 2 * (3^(a+c) * umax a) := by rw [Nat.pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide) hac) (umax_le a))
  have hr : 1 ≤ cutoff a b c f := Nat.le_max_left _ _
  have hr2 := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have hl : 2^f ≤ 2^f * (2^cutoff a b c f - 1) := Nat.le_mul_of_pos_right _ (by omega)
  by_cases hx : 256 ≤ f
  · have := Nat.pow_le_pow_right (by decide : 0 < 2) hx
    omega
  · omega

theorem gateBC_active {a b c u v : Nat} (hc : 1 ≤ c) (hu : u ≤ umax a)
    (hv : 0 < v) (eq : 3^a * u + (2^b - 1) = 2^(b+c) * v) :
    gateB a b = true ∧ gateC a b c = true ∧ v ≤ upperV a b c := by
  have hp : 0 < 2^b := Nat.pow_pos (by decide)
  have hq : 0 < 2^c := Nat.pow_pos (by decide)
  have hZ : 2^(b+c) * v ≤ upperZ a b := by
    rw [← eq]
    have := Nat.mul_le_mul_left (3^a) hu
    unfold upperZ
    omega
  rw [Nat.pow_add] at hZ
  have hV : v ≤ upperV a b c :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos hp hq)).mpr (by rw [Nat.mul_comm]; exact hZ)
  refine ⟨?_, ?_, hV⟩
  · simp only [gateB, decide_eq_true_eq]
    have h2 : 2 ≤ 2^c := Nat.pow_le_pow_right (n := 2) (by decide) hc
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h2)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) hZ)
  · simp only [gateC, decide_eq_true_eq]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hv hV)

theorem gateF_active {a b c f e v w : Nat} (hr : cutoff a b c f ≤ e)
    (hv : v ≤ upperV a b c) (hw : 0 < w)
    (eq : 3^c * v + (2^f - 1) = 2^(f+e) * w) :
    gateF a b c f = true := by
  have hp : 0 < 2^f := Nat.pow_pos (by decide)
  have hs := Nat.mul_le_mul_left (3^c) hv
  have hr' := Nat.mul_le_mul_left (2^f) (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  have hl := Nat.le_trans hr' (Nat.le_mul_of_pos_right _ hw)
  rw [Nat.pow_add] at eq
  simp only [gateF, decide_eq_true_eq, Nat.mul_sub, Nat.mul_one]
  omega

/-- Bounded Boolean loop with early exit at the first inactive guard. -/
def prefixChecks (gate test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | fuel+1 => if gate start then
      test start && prefixChecks gate test (start+1) fuel
    else true

theorem prefixChecks_sound {gate test : Nat → Bool} {i start fuel : Nat}
    (active : ∀ j, j ≤ i → gate j = true)
    (lo : start ≤ i) (hi : i < start+fuel)
    (ok : prefixChecks gate test start fuel = true) : test i = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [prefixChecks, active start lo, if_true, Bool.and_eq_true] at ok
    by_cases h : start = i
    · rw [← h]; exact ok.1
    · exact ih (start := start+1) (by omega) (by omega) ok.2

def tripleChecks (test : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (List.range' 1 75).all fun a =>
    prefixChecks (gateB a) (fun b =>
      prefixChecks (gateC a b) (fun c =>
        prefixChecks (gateF a b c) (test a b c) 1 256
      ) 1 (84-a)
    ) 1 256

/-- The finite guarded search visits every actual orbit satisfying the
    pair cap and the weighted lower threshold. No VM evaluation is used. -/
theorem tripleChecks_sound {test : Nat → Nat → Nat → Nat → Bool}
    (ok : tripleChecks test = true)
    {a b c f e x p y q z t : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y)
    (h₃ : run 1 c y q) (h₄ : run 0 f q z) (h₅ : run 1 e z t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (he : 1 ≤ e)
    (small : x+1 < 2^76) (pair : a+c ≤ 84)
    (weight : 46000 + 1000*(b+f) ≤ 585*(a+c+e)) :
    test a b c f = true ∧ b < 256 ∧ f < 256 := by
  obtain ⟨u, hu, hx, hp⟩ := odd_factor h₁
  obtain ⟨v, hv, hy, hq⟩ := odd_factor h₃
  obtain ⟨w, hw, hz, _⟩ := odd_factor h₅
  obtain ⟨ha',hu'⟩ := dyadic_bound hx hu small
  have hM : u ≤ umax a := by unfold umax; omega
  obtain ⟨bg,cg,hV⟩ := gateBC_active hc hM hv (pair_relation hp h₂ hy)
  have fg := gateF_active ((cutoff_iff he).mpr weight) hV hw (pair_relation hq h₄ hz)
  have b' := gateB_bound ha' bg
  have f' := gateF_bound pair bg fg
  unfold tripleChecks at ok
  have A := List.all_eq_true.mp ok a (List.mem_range'_1.mpr ⟨ha,ha'⟩)
  have B := prefixChecks_sound (fun _ h => gateB_down h bg) hb (by omega) A
  have C := prefixChecks_sound (fun _ h => gateC_down h cg) hc (by omega) B
  exact ⟨prefixChecks_sound (fun _ h => gateF_down h fg) hf (by omega) C, b', f'⟩

/-- A pair extending to 85 odd steps requires passing this congruence.
    The test checks the inverse and rejects every small positive solution. -/
def pairCheckAt (inv : Nat → Nat) (a b : Nat) : Bool :=
  let m := 2^(b+(85-a))
  if upperZ a b < m then true else
  decide (inv a * 3^a % m = 1) &&
    decide (umax a < m - (inv a * (2^b - 1) % m))

def pairChecks (inv : Nat → Nat) : Bool :=
  (List.range' 1 75).all fun a =>
    prefixChecks (gateB a) (pairCheckAt inv a) 1 256

theorem pairChecks_sound {inv : Nat → Nat} (ok : pairChecks inv = true)
    {a b c x p y q : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y) (h₃ : run 1 c y q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (small : x+1 < 2^76) :
    a+c ≤ 84 := by
  obtain ⟨u, hu, hx, hp⟩ := odd_factor h₁
  obtain ⟨v, hv, hy, _⟩ := odd_factor h₃
  obtain ⟨ha',hu'⟩ := dyadic_bound hx hu small
  have hM : u ≤ umax a := by unfold umax; omega
  have eq := pair_relation hp h₂ hy
  have bg := (gateBC_active hc hM hv eq).1
  have b' := gateB_bound ha' bg
  unfold pairChecks at ok
  have A := List.all_eq_true.mp ok a (List.mem_range'_1.mpr ⟨ha,ha'⟩)
  have B := prefixChecks_sound (fun _ h => gateB_down h bg) hb (by omega) A
  by_cases h : 85 ≤ a+c
  · have hd : 2^(b+(85-a)) ∣ 3^a * u + (2^b - 1) := by
      rw [eq]
      exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : b+(85-a) ≤ b+c))
        (Nat.dvd_mul_right _ _)
    have hm : 2^(b+(85-a)) ≤ upperZ a b := by
      have hh : 0 < 3^a * u + (2^b - 1) := by
        rw [eq]; exact Nat.mul_pos (Nat.pow_pos (by decide)) hv
      apply Nat.le_trans (Nat.le_of_dvd hh hd)
      have := Nat.mul_le_mul_left (3^a) hM
      have : 0 < 2^b := Nat.pow_pos (by decide)
      unfold upperZ
      omega
    simp only [pairCheckAt, Nat.not_lt_of_le hm, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at B
    have hsmall : u < 2^(b+(85-a)) := Nat.lt_of_lt_of_le hu'
      (Nat.pow_le_pow_right (by decide) (by omega))
    have := recover hu hsmall B.1 hd
    omega
  · omega

def pairInverse (a : Nat) : Nat :=
  let x := 3^a
  let m := 2^512
  let rec loop : Nat → Nat
    | 0 => 1
    | n+1 =>
       let y := loop n
       y * (m + 2 - x*y % m) % m
  loop 9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pairCheckVerified : pairChecks pairInverse = true := by decide +kernel

theorem weightedCoverage {test : Nat → Nat → Nat → Nat → Bool}
    (ok : tripleChecks test = true)
    {a b c f e x p y q z t : Nat}
    (h₁ : run 1 a x p) (h₂ : run 0 b p y)
    (h₃ : run 1 c y q) (h₄ : run 0 f q z) (h₅ : run 1 e z t)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hf : 1 ≤ f) (he : 1 ≤ e)
    (small : x+1 < 2^76) (weight : 46000 + 1000*(b+f) ≤ 585*(a+c+e)) :
    test a b c f = true ∧ a+c ≤ 84 ∧ b < 256 ∧ f < 256 := by
  have pair := pairChecks_sound pairCheckVerified h₁ h₂ h₃ ha hb hc small
  obtain ⟨ht, hbb, hff⟩ := tripleChecks_sound ok h₁ h₂ h₃ h₄ h₅ ha hb hc hf he small pair weight
  exact ⟨ht, pair, hbb, hff⟩

end AuditLocal
