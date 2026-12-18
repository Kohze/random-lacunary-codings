import PairReset
import BlockPartition
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

structure Reports (d : FilterChain p q κ) (ι : Type*) where
  rep : ∀ i, Report (p (d.n i+1)) ι
  kernel : ∀ i x, (d.block i).K x = (rep i).kernel (x (d.n i+1))
  visible : ∀ i j, j < i → ∀ x : Scales, ∀ a b, (rep j).readout.g a = (rep j).readout.g b →
    (d.block i).V (Function.update x (d.n j+1) a) =
      (d.block i).V (Function.update x (d.n j+1) b) ∧
    (d.block i).L (Function.update x (d.n j+1) a) =
      (d.block i).L (Function.update x (d.n j+1) b)

variable {d} (R : Reports d ι)

def Reports.Observed (i : ℕ) (H : Record A → ℝ → ℝ) :=
  ∀ j < i, respects (d.n j+1) (R.rep j).readout.g H

theorem Reports.pull_observed {i : ℕ} {H : Record A → ℝ → ℝ} (hh : R.Observed (i+1) H) :
    R.Observed i (pullLog (d.n i+1) H) := by
  intro j hj w a b h
  have he := hh j (by omega) w a b h
  have hne : d.n i + 1 ≠ d.n j + 1 := by
    have := d.block_before hj
    have := (d.block i).hsn
    omega
  have hv (v) : (reroll (d.n j+1) w v).1 (d.n i+1) = w.1 (d.n i+1) :=
    Function.update_of_ne hne _ _
  funext u
  simp only [pullLog,he,hv]

theorem Reports.mul_observed {i : ℕ} {G H : Record A → ℝ → ℝ}
    (hg : R.Observed i G) (hh : R.Observed i H) :
    R.Observed i (fun w u => G w u * H w u) := by
  intro j hj w a b h
  funext u
  simp only [hg j hj w a b h,hh j hj w a b h]

end FilterChain
end Irregular
