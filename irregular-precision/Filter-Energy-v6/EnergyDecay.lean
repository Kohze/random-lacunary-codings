import TotalEnergy
import Overhead
import InnovationTail

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

/-- The prefix margin survives summation over all admissible histories.
    The estimate uses the very same initial energy as the block chain. -/
theorem FilterChain.total_decay {A κ : Type*} [MeasurableSpace A] [Countable A]
    [MeasurableSingletonClass A] {p : ℕ → Measure ℝ} [∀ j, IsProbabilityMeasure (p j)]
    {q : ℕ → Measure A} [∀ j, IsProbabilityMeasure (q j)]
    (d : FilterChain p q κ) {S : ℕ → Finset ℤ} (hc : d.Covers S)
    (i : ℕ) {t : ℕ} (ht : t ∈ Icc (d.s i) (d.n i))
    {K : ℝ} (hK : 0 ≤ K) (hi : (i:ℝ) ≤ K * log (2+(t:ℝ)))
    (hs : ∀ j < i, ((S j).card:ℝ) ≤ exp (K*log (2+(t:ℝ))))
    (hp : ∀ j < i, d.price j ≤ exp (K*log (2+(t:ℝ)))) :
    Integrable (fun z => d.weightedTotal i t z ^ 2) (jointLaw p q) ∧
    (∫ z, d.weightedTotal i t z ^ 2 ∂jointLaw p q) ≤
      exp (-(t:ℝ)^(1/3:ℝ) + 3*K^2*(log (2+(t:ℝ)))^2) * d.initial.energy p q := by
  obtain ⟨hj,he⟩ := d.total_bound hc i ht
  refine ⟨hj,he.trans ?_⟩
  have h := d.overhead S i t hK hi hs hp
  unfold FilterChain.costEnvelope
  rw [exp_add,← mul_assoc,mul_left_comm _ (exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (exp_pos _).le)
    (Incoming.energy_nonneg _)

/-- A square estimate for the innovation under the reference probability
    law implies the summable absolute-mass bound. No division by the input
    energy or the multiplier constant is required. -/
theorem innovation_of_square {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (t : ℕ) {H E K C : ℝ}
    (hm : Measurable Z) (hi : Integrable (fun x => Z x ^ 2) μ)
    (he : (∫ x, Z x ^ 2 ∂μ) ≤ H *
      (exp (-(t:ℝ)^(1/3:ℝ) + 3*K^2*(log (2+(t:ℝ)))^2) * E))
    (hHE : H*E ≤ C^2 * exp (C*(log (2+(t:ℝ)))^2))
    (hC : 0 ≤ C) (hK : 3*K^2 ≤ C) :
    Integrable Z μ ∧ (∫ x, |Z x| ∂μ) ≤ innovationCost C t := by
  have hz : Integrable Z μ :=
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi).integrable one_le_two
  let m := ∫ x, |Z x| ∂μ
  have hs : m^2 ≤ ∫ x, Z x ^ 2 ∂μ := by
    have h₀ : (fun x => 2*m*|Z x|) ≤ (fun x => Z x^2) + (fun _ => m^2) := by
      intro x
      simp only [Pi.add_apply]
      nlinarith only [sq_nonneg (|Z x|-m),sq_abs (Z x)]
    have hh := integral_mono (hz.abs.const_mul (2*m)) (hi.add (integrable_const _)) h₀
    rw [integral_const_mul,integral_add' hi (integrable_const _),integral_const,
      probReal_univ,one_smul] at hh
    change 2*m*m ≤ _ at hh
    linarith only [hh]
  refine ⟨hz,le_of_sq_le_sq (hs.trans (he.trans ?_)) (mul_nonneg hC (exp_pos _).le)⟩
  rw [mul_left_comm H]
  refine (mul_le_mul_of_nonneg_left hHE (exp_pos _).le).trans ?_
  unfold innovationCost
  rw [mul_pow,mul_left_comm _ (C^2),sq (exp _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg (log (2+(t:ℝ))))]

end Irregular
