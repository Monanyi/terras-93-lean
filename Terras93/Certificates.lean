import Terras93.Definitions

namespace Terras93

set_option maxRecDepth 8192

def recordSeed : Nat := 2358909599867980429759

def recordPeak : Nat := 494114680693632162318569565806744468898092

def peakThrough (n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 => max (orbit n (k + 1)) (peakThrough n k)

/-- Linear-time checker returns (terminal state, peak). -/
def scanPeak (x peak : Nat) : Nat → Nat × Nat
  | 0 => (x, max peak x)
  | k + 1 => scanPeak (step x) (max peak x) k

theorem orbitShift (n k : Nat) : orbit (step n) k = orbit n (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [orbit, ih]

theorem peakShift (n k : Nat) :
    peakThrough n (k + 1) = max n (peakThrough (step n) k) := by
  induction k with
  | zero => simp [peakThrough, orbit, Nat.max_comm]
  | succ k ih =>
    change max (orbit n (k + 2)) (peakThrough n (k + 1)) =
      max n (max (orbit (step n) (k + 1)) (peakThrough (step n) k))
    rw [orbitShift, ih, Nat.max_left_comm]

theorem scanPeakCorrect (x peak k : Nat) :
    scanPeak x peak k = (orbit x k, max peak (peakThrough x k)) := by
  induction k generalizing x peak with
  | zero => rfl
  | succ k ih => rw [scanPeak, ih, orbitShift, peakShift, Nat.max_assoc]

theorem scanPeakTerminal (n k z p : Nat)
    (h : scanPeak n n k = (z, p)) : orbit n k = z := by
  rw [scanPeakCorrect] at h
  exact congrArg Prod.fst h

/-- A finite compiled check of the record witness, not its all-smaller-seed property. -/
theorem recordWitness :
    scanPeak recordSeed recordSeed 1027 = (1, recordPeak) := by native_decide

theorem recordTerminal : orbit recordSeed 1027 = 1 :=
  scanPeakTerminal recordSeed 1027 1 recordPeak recordWitness

structure SieveStats where
  pairs : Nat := 0
  triples : Nat := 0
  hits : Nat := 0
  maxOdd : Nat := 0
  maxFourth : Nat := 0
  deriving DecidableEq, Repr

private def valTwo (n : Nat) : Nat := Nat.log2 (Nat.gcd n (2 ^ (512 : Nat)))

private def negResidue (x m : Nat) : Nat := (m - x % m) % m

private def invOdd (x : Nat) : Nat := Id.run do
  let m := 2 ^ (512 : Nat)
  let mut y := 1
  for _ in [:9] do
    y := (y * (m + 2 - (x * y) % m)) % m
  return y

/-- Literal finite checker for the pair/triple loops described in the paper.
The proof that passing this computation implies the universal run lemma is separate. -/
def runSieve : Option SieveStats := Id.run do
  let p := (List.range 513).toArray.map (fun i => (2 : Nat) ^ i)
  let c3 := (List.range 401).toArray.map (fun i => (3 : Nat) ^ i)
  let inv := (List.range 92).toArray.map (fun i => invOdd c3[i]!)
  let mut stats : SieveStats := {}
  for a in [1:76] do
    let m := p[76-a]! - 1
    let A := c3[a]!
    for b in [1:257] do
      let J := p[b]!
      let Z := A*m+J-1
      if Z < 2*J then break
      if b == 256 then return none
      let pairMod := J*p[85-a]!
      if Z ≥ pairMod then
        stats := { stats with pairs := stats.pairs+1 }
        if (negResidue (J-1) pairMod*inv[a]!) % pairMod ≤ m then return none
      for c in [1:85-a] do
        let D := J*p[c]!
        let V := Z/D
        if V == 0 then break
        for f in [1:257] do
          let F := p[f]!
          let R := max 1 ((46000+1000*(b+f)+584)/585-a-c)
          if R > 512 then return none
          let E := p[R]!
          if c3[c]!*V-1 < F*(E-1) then break
          if f == 256 then return none
          let modulo := D*F*E
          if modulo ≤ m || modulo > p[512]! then return none
          stats := { stats with triples := stats.triples+1 }
          let u := (negResidue (c3[c]!*(J-1)+D*(F-1)) modulo*inv[a+c]!) % modulo
          if u > m then continue
          let v := (A*u+J-1)/D
          if v % 2 == 0 then continue
          let z := c3[c]!*v+F-1
          let e := valTwo z-f
          if f+e > 512 || e > 400 then return none
          let w := z/p[f+e]!
          let afterOdd := c3[e]!*w-1
          if afterOdd == 0 then return none
          let g := valTwo afterOdd
          if g ≥ 512 then return none
          let fourth := valTwo (1+afterOdd/p[g]!)
          if valTwo (p[a]!*u) != a || valTwo (A*u-1) != b ||
             valTwo (c3[c]!*v-1) != f || e < R then return none
          stats := { stats with hits := stats.hits+1, maxOdd := max stats.maxOdd (a+c+e), maxFourth := max stats.maxFourth fourth }
  return some stats

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem sieveEvaluation :
    runSieve = some ⟨3827, 1728052, 13, 85, 2⟩ := by native_decide

end Terras93
