import CycleInputs
open MeasureTheory Real Set
noncomputable section
namespace Lacunary

/-- At the halfway level the scale ratio is exponentially small. -/
theorem halfway_scale {u : ℝ} (hu : 4 ≤ u) :
    ouScale (u/2) / ouScale u ≤ 8 * exp (-(3*u^2/8)) := by
  have hp : 0 < u := by linarith
  have ht : 0 < u/2 := by linarith
  have hv := ouScale_pos hp
  have hw := ouScale_pos ht
  have h₁ := (abs_le.mp (ouScale_bound ht)).2
  have h₂ := (abs_le.mp (ouScale_reciprocal (show 2 ≤ u by linarith))).2
  have hl : (u/2)*ouScale (u/2) / exp ((u/2)^2/2) ≤ 2 := by
    have h : 4 / (u/2)^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hr : exp (u^2/2) / (u*ouScale u) ≤ 2 := by
    have h : 4 / u^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have h := mul_le_mul hl hr (by positivity) (by norm_num)
  rw [show -(3*u^2/8) = (u/2)^2/2 - u^2/2 by ring,exp_sub]
  field_simp at h ⊢
  nlinarith

/-- Inputs for the initial leg only. The first is a Gaussian tail
estimate. The second is the exit inequality on paths starting below
the halfway level. No stationarity of later cycles is used here. -/
theorem initial_leg_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : CycleWindow} (A : CycleExperiment P G)
    {u : ℝ} (hu : 4 ≤ u)
    (ht : P.real {ω | u/2 ≤ A.X ω G.a} ≤ exp (-(u^2/8)))
    (hx : P.real (beforeStart A u ∩ {ω | A.X ω G.a < u/2}) ≤ ouScale (u/2) / ouScale u) :
    P.real (beforeStart A u) ≤ 9 * exp (-(u^2/8)) := by
  have h : beforeStart A u ⊆ {ω | u/2 ≤ A.X ω G.a} ∪
      (beforeStart A u ∩ {ω | A.X ω G.a < u/2}) := by
    intro ω hω
    exact (le_or_gt (u/2) (A.X ω G.a)).imp_right fun hh => ⟨hω,hh⟩
  have he := (measureReal_mono h).trans ((measureReal_union_le _ _).trans
    (add_le_add ht (hx.trans (halfway_scale hu))))
  have hb : exp (-(3*u^2/8)) ≤ exp (-(u^2/8)) := exp_le_exp.mpr (by nlinarith)
  linarith

end Lacunary
