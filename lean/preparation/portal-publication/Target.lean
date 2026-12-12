import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    let geometricMean := Real.sqrt (x * y)
    let arithmeticMean := (x + y) / 2
    let midpoint := (geometricMean + arithmeticMean) / 2
    let logRatio := Real.log
      (Real.Gamma (1 + x) * Real.Gamma (1 + y) / Real.Gamma (1 + arithmeticMean) ^ 2)
    let scaledZeta : ℝ → ℝ := fun u =>
      ((x - y) / 2) ^ 2 * tsum (fun k : ℕ => 1 / ((k : ℝ) + (1 + u)) ^ 2)
    let meshWidth : ℕ → ℝ := fun n =>
      (arithmeticMean - geometricMean) / ((n : ℝ) + 1)
    let estimate : ℕ → ℝ := fun n =>
      geometricMean + meshWidth n * (Finset.sum (Finset.range (n + 1)) fun k =>
        if logRatio < scaledZeta (geometricMean + ((k : ℝ) + 1) * meshWidth n)
        then (1 : ℝ)
        else 0)
    ∃ t : ℝ,
      geometricMean ≤ t ∧ t ≤ arithmeticMean ∧ scaledZeta t = logRatio ∧
      (∀ u : ℝ, geometricMean ≤ u → u ≤ arithmeticMean → scaledZeta u = logRatio → u = t) ∧
      (x ≠ y → geometricMean < t ∧ t < arithmeticMean) ∧
      (x = y → t = x ∧ |t - midpoint| = 0) ∧
      (t < midpoint ↔ scaledZeta midpoint < logRatio) ∧
      (t = midpoint ↔ scaledZeta midpoint = logRatio) ∧
      (midpoint < t ↔ logRatio < scaledZeta midpoint) ∧
      (∀ n : ℕ, estimate n ≤ t ∧ t ≤ estimate n + meshWidth n) ∧
      Filter.Tendsto estimate Filter.atTop (nhds t) ∧
      Filter.Tendsto (fun n : ℕ => |estimate n - midpoint|) Filter.atTop (nhds (|t - midpoint|))
