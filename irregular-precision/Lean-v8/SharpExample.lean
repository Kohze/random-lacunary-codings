import SharpClock

open Filter Real
open scoped Topology
noncomputable section
namespace Irregular

def sharpCalendar : Resets :=
  logarithmicResets (1/1024) (log 2/8) (by norm_num) (by norm_num)

theorem sharp_parameters :
    let I := log 2
    let χ := I/4
    let γ := I/8
    0 < γ ∧ γ < χ ∧ 4 * sharpCalendar.δ * (1 + χ + I + log 2) < χ - γ ∧
    (∀ j : ℕ, 1 ≤ j → 0 ≤ sharpCalendar.g j ∧ sharpCalendar.g j ≤ γ * j) ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → sharpCalendar.g i ≤ sharpCalendar.g j) := by
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at hh
  have h : 0 < log 2 := Real.log_pos (by norm_num)
  dsimp only [sharpCalendar,logarithmicResets]
  refine ⟨by positivity,by linarith,by linarith,?_,?_⟩
  · intro j hj
    exact ⟨le_min (Real.log_nonneg (by exact_mod_cast hj)) (by positivity),min_le_right _ _⟩
  · intro i j hi hij
    have hp : (0:ℝ) < i := by exact_mod_cast hi
    exact min_le_min (Real.log_le_log hp (by exact_mod_cast hij))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by positivity))

/-- The count discrepancy may be made little-o of both the prescribed
    enlarged scale and the square-root scale. The same calendar, drift and
    noise parameters work for all divergent allowance functions. -/
theorem sharp_gaussian_example (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) :
    ∃ O U : Set ℕ,
      Tendsto (fun t : ℕ => (observationCount O t : ℝ) / t) atTop (𝓝 (1/2)) ∧
      Tendsto (fun t : ℕ => (observationCount U t : ℝ) / t) atTop (𝓝 (1/2)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℕ in atTop,
        |(observationCount O t:ℝ) - observationCount U t| ≤ ε * √(t:ℝ) ∧
        |(observationCount O t:ℝ) - observationCount U t| ≤
          ε * A t * √(t:ℝ) / √(log (log (t:ℝ)))) ∧
      ¬ Summable (maskedMass sharpCalendar O (log 2) 0 (log 2/4) (√(1/12))) ∧
      Summable (maskedMass sharpCalendar U (log 2) 0 (log 2/4) (√(1/12))) := by
  let L := fun t : ℕ => √(log (log (t:ℝ)))
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  let W := fun t => min (√(A t)) (√(L t))
  have hw : Tendsto W atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(Real.tendsto_sqrt_atTop.comp hA).eventually (eventually_ge_atTop b),
      (Real.tendsto_sqrt_atTop.comp hL).eventually (eventually_ge_atTop b)] with i h₁ h₂
    exact le_min h₁ h₂
  obtain ⟨O,U,K,hK,hO,hU,hgap,ho,hu⟩ := dyadic_mass_sharpness sharpCalendar
    (fun _ => rfl) (by norm_num : (0:ℝ) ≤ 2)
    (log_reset_growth (1/1024) (log 2/8) (by norm_num) (by norm_num))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)) (by positivity : 0 < √(1/12)) W hw
  refine ⟨O,U,hO,hU,?_,ho,hu⟩
  intro ε he
  have bound (x : ℝ) (hx : 0 ≤ x) (h : K/ε ≤ √x) : K*√x ≤ ε*x := by
    have h' := (div_le_iff₀ he).mp h
    exact (mul_le_mul_of_nonneg_right h' (sqrt_nonneg _)).trans_eq
      (by rw [mul_comm (√x), mul_assoc, ← sq, Real.sq_sqrt hx])
  filter_upwards [hgap,hw.eventually (eventually_ge_atTop (K/ε)),
    hL.eventually (eventually_gt_atTop 0), hA.eventually (eventually_ge_atTop 0)] with t h hh hl ha
  have h₁ := (mul_le_mul_of_nonneg_left (min_le_right (√(A t)) (√(L t))) hK.le).trans
    (bound _ hl.le (hh.trans (min_le_right _ _)))
  have h₂ := (mul_le_mul_of_nonneg_left (min_le_left (√(A t)) (√(L t))) hK.le).trans
    (bound _ ha (hh.trans (min_le_left _ _)))
  constructor
  · refine h.trans ((div_le_iff₀ hl).mpr ?_)
    exact (mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg _)).trans_eq (by ring)
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (sqrt_nonneg _)) hl.le)

end Irregular
