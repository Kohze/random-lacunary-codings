import MixedCov

open MeasureTheory ProbabilityTheory Real
noncomputable section
namespace Irregular

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {n : ℕ}
    {μ : Measure Ω}

/-- Transport the early set, the crossing and their intersection simultaneously. -/
theorem pair_covariance (ν : Measure Y) [IsProbabilityMeasure ν]
    (u : Ω → ((Fin n → ℝ) × Y) × ℝ)
    (hu : HasLaw u (((gaussianAxes n).prod ν).prod (gaussianReal 0 1)) μ)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A)
    {f : (Fin n → ℝ) × Y → ℝ} (hf : Measurable f)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hl : ∀ y, AxisLip (fun x => f (x,y)) d)
    {D : ℝ} (hD : √(∑ i, d i ^ 2) ≤ D)
    {E F : Set Ω} (hE : ∀ᵐ ω ∂μ, ω ∈ E ↔ (u ω).1.1 ∈ A)
    (hF : ∀ᵐ ω ∂μ, ω ∈ F ↔ f (u ω).1 < (u ω).2) :
    |μ.real (E ∩ F) - μ.real E * μ.real F| ≤ D * √(μ.real E * μ.real F) := by
  let X := ((Fin n → ℝ) × Y) × ℝ
  let ρ := ((gaussianAxes n).prod ν).prod (gaussianReal 0 1)
  let U := {p : X | p.1.1 ∈ A}
  let V := {p : X | f p.1 < p.2}
  have hm : MeasurableSet U := (hA.preimage measurable_fst).preimage measurable_fst
  have hn : MeasurableSet V := measurableSet_lt (hf.comp measurable_fst) measurable_snd
  have tr (S : Set Ω) (T : Set X) (ht : MeasurableSet T)
      (h : ∀ᵐ ω ∂μ, ω ∈ S ↔ u ω ∈ T) : μ.real S = ρ.real T := by
    have he : S =ᵐ[μ] u ⁻¹' T := h.mono fun _ he => propext he
    unfold Measure.real
    rw [measure_congr he, ← Measure.map_apply_of_aemeasurable hu.aemeasurable ht, hu.map_eq]
  rw [tr E U hm hE,tr F V hn hF,tr (E ∩ F) (U ∩ V) (hm.inter hn)
      (by filter_upwards [hE,hF] with ω he hf'; exact and_congr he hf')]
  exact mixed_gaussian_cov ν hA hf d hd hl hD

end Irregular
