import ExitCalibration
import BarrierModulus
open Real Set Filter
noncomputable section
namespace Lacunary

/-- Simultaneous deterministic bounds on the intensity and the
moving barrier over an entire horizon in logarithmic time. -/
structure ScheduleBounds (w : ℝ → ℝ) (c k M D T : ℝ) : Prop where
  low : ∀ s ∈ Icc (c*T) T, 1/T ≤ intensity w s
  high : ∀ s ∈ Icc (c*T) T, intensity w s ≤ M*log (log T)/T
  ilipschitz : ∀ s ∈ Icc (c*T) T, ∀ t ∈ Icc (c*T) T,
    |intensity w s - intensity w t| ≤ (D*(log T)^2/T^2)*|s-t|
  blipschitz : ∀ s ∈ Icc (c*T) T, ∀ t ∈ Icc (c*T) T, |ouBarrier w s - ouBarrier w t| ≤ |s-t|
  correction : ∀ s ∈ Icc (c*T) T, |ouConstant| ≤ √(log s)
  level : ∀ s ∈ Icc (c*T) T, (2*k)^2 ≤ log s
  growth : ∀ s ∈ Icc (c*T) T, 1 ≤ w (log s) ∧ w (log s) ≤ log s
  lower : ∀ s ∈ Icc (c*T) T, √(log T) ≤ ouBarrier w s - k/log T
  upper : ∀ s ∈ Icc (c*T) T, ouBarrier w s + k/log T ≤ 3*√(log T)
  log_range : ∀ s ∈ Icc (c*T) T, log T / 2 ≤ log s ∧ log s ≤ log T

end Lacunary
