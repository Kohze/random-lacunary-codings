import CellPairTail

open ProbabilityTheory MeasureTheory Real Set
noncomputable section
namespace Irregular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U V : Ω → ℝ}

theorem cell_tail_probability (hU : HasLaw U (gaussianReal 0 1) μ) (x : ℝ) :
    μ.real {ω | x < U ω} = normalTail x := by
  unfold normalTail Measure.real
  rw [← hU.map_eq, Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Ioi]
  rfl

theorem cell_marginal_probability (hU : HasLaw U (gaussianReal 0 1) μ)
    {h : ℝ} (hh : 0 ≤ h) :
    cellStep * normalTail (√h) ≤ μ.real {ω | √(h+1) < U ω} := by
  rw [cell_tail_probability hU]
  exact cell_step_tail hh

private theorem projected_threshold {h d : ℝ} (hh : 0 ≤ h) :
    √(2*h/(1+exp (-d/2))) = (√h + √h) / √(2*(1+exp (-d/2))) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity),
    ← two_mul,mul_pow,Real.sq_sqrt hh]
  field_simp

/-- Intersecting the two strict representative events forces a crossing
both at the higher level and along the normalized sum of the projections.
No independence is assumed between the two coordinates. -/
theorem cell_joint_probability {h j d L : ℝ}
    (hU : HasLaw U (gaussianReal 0 1) μ) (hV : HasLaw V (gaussianReal 0 1) μ)
    (hS : HasLaw (fun ω => (U ω + V ω) / √(2*(1+exp (-d/2)))) (gaussianReal 0 1) μ)
    (hh : 1 ≤ h) (hj : h ≤ j) (hd : 0 ≤ d) (hL : d ≤ L) :
    μ.real ({ω | √(h+1) < U ω} ∩ {ω | √(j+1) < V ω}) ≤
      normalTail (√h) * exp (-cellDecay L * ((j-h)+h*d)) := by
  let _ := hU.isProbabilityMeasure
  refine cell_pair_tail hh hj hd hL ?_ ?_
  · rw [← cell_tail_probability hV]
    exact measureReal_mono fun _ hω =>
      lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith : j ≤ j+1)) hω.2
  · rw [← cell_tail_probability hS]
    refine measureReal_mono ?_
    intro ω hω
    change √(2*h/(1+exp (-d/2))) < (U ω + V ω) / √(2*(1+exp (-d/2)))
    rw [projected_threshold (by linarith : 0 ≤ h)]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact add_lt_add (lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith : h ≤ h+1)) hω.1)
      (lt_of_le_of_lt (Real.sqrt_le_sqrt (by linarith : h ≤ j+1)) hω.2)

end Irregular
