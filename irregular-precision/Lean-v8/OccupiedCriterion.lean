import GeneralBridge

open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

def roughEnvelope (O : Set ℕ) (θ C : ℝ) : Prop :=
  ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-θ*t| ≤ C*√(t:ℝ)*roughRate t

/-- A sufficient cutoff, uniform over masks with the same envelope. -/
def lateCutoff (I v τ d c C : ℝ) :=
  max 3 (max ((8*I*C*√c/d)^2) (64*c*(v+τ^2)/d^2))

def occupiedSeries (q : Resets) (O : Set ℕ) (I v χ τ γ K : ℝ) (i : ℕ) :=
  lateCost K (observationCount O) I (√(v*(χ/I)+τ^2)) (χ/I) (χ-γ) (q.s i) (lastDate q i)

/-- Gaussian part of the occupied-cell criterion in manuscript Theorem 10.
    The full score includes all eligible windows and all preceding long profits. -/
theorem occupied_criterion (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O : Set ℕ) {I v χ τ γ C K : ℝ} (hg : 0 < γ) (hd : γ < χ)
    (hi : χ < I) (hv : 0 ≤ v) (ht : 0 < τ) (hg' : ∀ j, q.g j = γ*j)
    (hC : 1 ≤ C) (ho : roughEnvelope O (χ/I) C)
    (hk : lateCutoff I v τ (χ-γ) c C ≤ K) :
    Summable (maskedMass q O I v χ τ) ↔ Summable (occupiedSeries q O I v χ τ γ K) := by
  have hI := (hg.trans hd).trans hi
  have hD := sub_pos.mpr hd
  have hk₁ : 1 ≤ K := le_trans (by norm_num : (1:ℝ) ≤ 3) ((le_max_left _ _).trans hk)
  have hk₂ := (le_max_right _ _).trans hk
  refine general_explicit_test q hc hr O hI hv hg hd ht (mul_div_cancel₀ χ hI.ne')
    hC hg' ho hk₁ ?_ ?_
  · rw [mul_comm (χ-γ),← div_le_iff₀ hD]
    exact Real.le_sqrt_of_sq_le ((le_max_left _ _).trans hk₂)
  · rw [mul_comm ((χ-γ)^2),← div_le_iff₀ (by positivity)]
    exact (le_max_right _ _).trans hk₂

/-- Changing the mask within the critical scale preserves convergence.
    The constant in the count discrepancy can be arbitrarily large. -/
theorem occupied_stability (q : Resets) {c : ℝ} (hc : 0 < c) (hr : quadraticResets q c)
    (O U : Set ℕ) {I v χ τ γ C D : ℝ} (hg : 0 < γ) (hd : γ < χ)
    (hi : χ < I) (hv : 0 ≤ v) (ht : 0 < τ) (hg' : ∀ j, q.g j = γ*j)
    (hC : 1 ≤ C) (ho : roughEnvelope O (χ/I) C) (hu : roughEnvelope U (χ/I) C)
    (hgap : ∀ᶠ t : ℕ in atTop, |(observationCount O t:ℝ)-observationCount U t| ≤
      D*√(t:ℝ)/roughRate t) :
    Summable (maskedMass q O I v χ τ) ↔ Summable (maskedMass q U I v χ τ) := by
  have hx := hg.trans hd
  have hI := hx.trans hi
  let K := lateCutoff I v τ (χ-γ) c C
  have hK : 1 ≤ K := le_trans (by norm_num : (1:ℝ) ≤ 3) (le_max_left _ _)
  rw [occupied_criterion q hc hr O hg hd hi hv ht hg' hC ho (le_refl K),
    occupied_criterion q hc hr U hg hd hi hv ht hg' hC hu (le_refl K)]
  have hCD : 1 ≤ max C D := hC.trans (le_max_left _ _)
  have enlarge (B : Set ℕ) (h : roughEnvelope B (χ/I) C) :
      roughEnvelope B (χ/I) (max C D) := by
    unfold roughEnvelope at *
    filter_upwards [h] with t h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _)) (sqrt_nonneg _))
  refine general_cost_stability q hc hr O U (χ-γ) hI.le
    (by positivity : 0 < √(v*(χ/I)+τ^2)) hCD hK (enlarge _ ho) (enlarge _ hu) ?_
  filter_upwards [hgap] with t hh
  exact hh.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)) (sqrt_nonneg _))

end Irregular
