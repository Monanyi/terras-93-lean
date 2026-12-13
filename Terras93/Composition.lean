import Terras93.Certificates

namespace Terras93

theorem scanPeakIdem (x peak k : Nat) :
    scanPeak x (max peak x) k = scanPeak x peak k := by
  cases k <;> simp [scanPeak, Nat.max_assoc]

theorem scanPeakAppend (x peak a b : Nat) :
    scanPeak x peak (a + b) =
      scanPeak (scanPeak x peak a).1 (scanPeak x peak a).2 b := by
  induction a generalizing x peak with
  | zero => simp [scanPeak, scanPeakIdem]
  | succ a ih =>
    simpa only [Nat.succ_add, scanPeak] using ih (step x) (max peak x)

end Terras93
