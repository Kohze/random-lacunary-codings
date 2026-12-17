import CycleProbability
import CycleError
open MeasureTheory ProbabilityTheory Finset Real
noncomputable section
namespace Lacunary

/-- An additive grid error q and a relative error r per cycle combine
without a factor proportional to the number of cycles. -/
def hazardError (Q q r : ℝ) := q + r*(Q+q)

theorem accumulated_hazard (k : ℕ) (p z : ℕ → ℝ) {Q q r : ℝ}
    (hr : 0 ≤ r) (hz : |(∑ i ∈ range k, z i) - Q| ≤ q)
    (hp : ∀ i < k, |p i - z i| ≤ r * z i) :
    |(∑ i ∈ range k, p i) - Q| ≤ hazardError Q q r := by
  have h := Finset.sum_le_sum (s := range k)
    (fun i hi => hp i (mem_range.mp hi))
  rw [← Finset.mul_sum] at h
  have hc := (Finset.abs_sum_le_sum_abs _ _).trans h
  rw [Finset.sum_sub_distrib] at hc
  have hu : ∑ i ∈ range k, z i ≤ Q+q := by linarith [(abs_le.mp hz).2]
  have hb := hc.trans (mul_le_mul_of_nonneg_left hu hr)
  unfold hazardError
  rw [add_comm]
  exact (abs_sub_le _ (∑ i ∈ range k, z i) _).trans (add_le_add hb hz)

theorem small_cycle_squares (k : ℕ) (p : ℕ → ℝ) {Q E B : ℝ}
    (hB : 0 ≤ B) (hp : ∀ i < k, 0 ≤ p i ∧ p i ≤ B)
    (hs : |(∑ i ∈ range k, p i) - Q| ≤ E) :
    ∑ i ∈ range k, (p i)^2 ≤ B * (Q + E) := by
  have hu : ∑ i ∈ range k, p i ≤ Q+E := by linarith [(abs_le.mp hs).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hB)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    obtain ⟨hl,hh⟩ := hp i (mem_range.mp hi)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hh hl

/-- Quantitative comparison with a prescribed integral. The total cost
of exceptions is multiplied by exp Q before taking the limit. -/
theorem finite_walk_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : CycleWindow} (A : CycleExperiment P G)
    (e : ℕ → ℝ) (he : ∀ j, G.sample j → |e j| ≤ G.κ)
    {Q E B ε : ℝ} (hB : 0 ≤ B) (hb : B ≤ 1/2)
    (hε : P.real A.clockError + P.real A.pathError ≤ ε)
    (hn : ∀ i < G.n, A.p (-G.shift) i ≤ B)
    (hm : ∀ i < G.m, A.p G.shift i ≤ B)
    (hl : |(∑ i ∈ range G.n, A.p (-G.shift) i) - Q| ≤ E)
    (hu : |(∑ i ∈ range G.m, A.p G.shift i) - Q| ≤ E) :
    exp (-E - 2* (B*(Q+E))) - ε * exp Q ≤ P.real (A.walkEvent e) * exp Q ∧
    P.real (A.walkEvent e) * exp Q ≤ exp E + ε * exp Q := by
  obtain ⟨h₁,h₂⟩ := A.sandwich e he hε
  have hs := small_cycle_squares G.n (A.p (-G.shift)) hB
    (fun i hi => ⟨measureReal_nonneg, hn i hi⟩) hl
  obtain ⟨h₃,h₄⟩ := avoidance_relative_error _ _ _ _ _ _ _ _
    (fun i hi => ⟨measureReal_nonneg,(hn i (mem_range.mp hi)).trans hb⟩)
    (fun i hi => ⟨measureReal_nonneg,(hm i (mem_range.mp hi)).trans hb⟩) hl hu h₁ h₂
  unfold CycleExperiment.p at hs
  refine ⟨le_trans ?_ h₃,h₄⟩
  exact sub_le_sub (exp_le_exp.mpr (by linarith only [hs])) le_rfl

end Lacunary
