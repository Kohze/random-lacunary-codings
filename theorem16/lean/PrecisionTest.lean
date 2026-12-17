import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.StrongLaw
open MeasureTheory Set Real Filter
noncomputable section
namespace Lacunary

def rate (B : ℝ → ℝ) (x : ℝ) := log x * exp (-B x)

private lemma rate_meas {B : ℝ → ℝ} (hB : Measurable B) : Measurable (rate B) := by
  unfold rate
  fun_prop

private lemma compare_rate {B D : ℝ → ℝ} {a K : ℝ} (ha : 1 < a) (hB : Measurable B)
    (hd : ∀ x > a, D x - B x ≤ K) (h : IntegrableOn (rate D) (Ioi a)) :
    IntegrableOn (rate B) (Ioi a) := by
  refine (Integrable.const_mul (c := exp K) h).mono' (rate_meas hB).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := Real.log_pos (ha.trans hx)
  unfold rate
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos hp (exp_pos _)),mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hd x hx])) hp.le

/-- Bounded additive errors in the averaged boundary do not affect the
second critical exponent. This includes the case β = 2. -/
theorem critical_integrability {a β K : ℝ} (ha : 1 < a) {B : ℝ → ℝ}
    (hB : Measurable B) (h : ∀ x > a, |B x - (log x + β * log (log x))| ≤ K) :
    IntegrableOn (rate B) (Ioi a) ↔ 2 < β := by
  let D (x : ℝ) := log x + β * log (log x)
  have hD : Measurable D := by unfold D; fun_prop
  have hc : IntegrableOn (rate B) (Ioi a) ↔ IntegrableOn (rate D) (Ioi a) :=
    ⟨compare_rate (K := K) ha hD (fun x hx => (abs_le.mp (h x hx)).2),
      compare_rate (K := K) ha hB (fun x hx => by unfold D; linarith [(abs_le.mp (h x hx)).1])⟩
  have ha0 : 0 < a := zero_lt_one.trans ha
  have he : InjOn log (Ioi a) :=
    Real.strictMonoOn_log.injOn.mono (Ioi_subset_Ioi ha0.le)
  have hf : ∀ x ∈ Ioi a, HasDerivWithinAt log (x⁻¹) (Ioi a) x :=
    fun x hx => (Real.hasDerivAt_log (ha0.trans hx).ne').hasDerivWithinAt
  have hs := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf he
    (fun y : ℝ => y ^ (1-β))
  rw [Real.image_log_Ioi ha0, integrableOn_Ioi_rpow_iff (log_pos ha)] at hs
  rw [hc,show 2 < β ↔ 1 - β < -1 by constructor <;> intro ht <;> linarith,hs]
  apply integrableOn_congr_fun _ measurableSet_Ioi
  intro x hx
  have hp : 0 < x := ha0.trans hx
  have hl := log_pos (ha.trans hx)
  dsimp only [rate,D]
  rw [smul_eq_mul,abs_of_pos (inv_pos.mpr hp),Real.rpow_def_of_pos hl,
    show -(log x + β * log (log x)) = -log x + -(β * log (log x)) by ring,
    exp_add,exp_neg (log x),exp_log hp,
    show log (log x) * (1-β) = log (log x) + -(β * log (log x)) by ring,
    exp_add,exp_log hl]
  ring

end Lacunary
