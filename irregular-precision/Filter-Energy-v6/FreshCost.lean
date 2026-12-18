import ChannelKernel
import ClassBounds

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {Ω κ : Type*} [MeasurableSpace Ω]

def freshCost (a b : ℝ) (ρ ψ : ℝ → ℝ) (T : Finset κ) (B : κ → Set ℝ)
    (h : ℝ → ℂ) (F : ℝ → ℂ) (s : ℝ) :=
  ∑ i ∈ T, (∫ y in B i, ψ y) * binResponse F (logDensity ψ) ρ h s a b (exp ⁻¹' B i)

theorem fresh_nonneg (a b : ℝ) {ρ ψ : ℝ → ℝ} (T : Finset κ) (B : κ → Set ℝ)
    (h : ℝ → ℂ) (F : ℝ → ℂ) (s : ℝ) (hr : ∀ x, 0 ≤ ρ x) (hp : ∀ x, 0 ≤ ψ x) :
    0 ≤ freshCost a b ρ ψ T B h F s := by
  apply sum_nonneg
  intro i _
  exact mul_nonneg (integral_nonneg hp) (integral_nonneg fun x =>
    integral_nonneg fun _ => mul_nonneg (hr x) (sq_nonneg _))

theorem fresh_measurable (a b : ℝ) {ρ ψ : ℝ → ℝ} (T : Finset κ) (B : κ → Set ℝ)
    {h : ℝ → ℂ} {F : Ω → ℝ → ℂ} {s : Ω → ℝ}
    (hr : Measurable ρ) (hp : Measurable ψ) (hh : Measurable h)
    (hB : ∀ i ∈ T, MeasurableSet (B i))
    (hF : Measurable (Function.uncurry F)) (hs : Measurable s) :
    Measurable fun ω => freshCost a b ρ ψ T B h (F ω) (s ω) := by
  unfold freshCost
  apply Finset.measurable_fun_sum
  intro i hi
  let K := binDensity volume (logDensity ψ) (exp ⁻¹' B i)
  have hK : Measurable K :=
    ((logDensity_measurable hp).indicator ((hB i hi).preimage Real.measurable_exp)).div_const _
  have hm : Measurable fun v : ((Ω × ℝ) × ℝ) × ℝ =>
      logSignal (shiftedInput (F v.1.1.1) K v.1.2) h (s v.1.1.1) v.1.1.2 v.2 := by
    have hf : Measurable fun v : ((Ω × ℝ) × ℝ) × ℝ => F v.1.1.1 v.2 :=
      hF.comp (((measurable_fst.comp measurable_fst).comp measurable_fst).prodMk measurable_snd)
    unfold logSignal shiftedInput
    exact (hh.comp (by fun_prop)).mul (hf.mul (by fun_prop))
  have hz : Measurable fun v : (Ω × ℝ) × ℝ =>
      squareResponse (F v.1.1) K ρ h (s v.1.1) v.2 v.1.2 :=
    (hr.comp (measurable_snd.comp measurable_fst)).mul
      (hm.stronglyMeasurable.integral_prod_right'.measurable.norm.pow_const 2)
  have hx : Measurable fun v : Ω × ℝ => ∫ z,
      squareResponse (F v.1) K ρ h (s v.1) z v.2 :=
    hz.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul (hx.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Set.Ioc a b))).measurable

/-- A joint incoming profile and scale may depend arbitrarily on the past.
    The next multiplier and bin are integrated under their product law. -/
def FreshBound (a b : ℝ) (ρ ψ : ℝ → ℝ) (T : Finset κ) (B : κ → Set ℝ)
    (h : ℝ → ℂ) (L G U : ℝ) : Prop :=
  Measurable ρ ∧ Measurable ψ ∧ Measurable h ∧ (∀ i ∈ T, MeasurableSet (B i)) ∧
  (∀ x, 0 ≤ ρ x) ∧ (∀ x, 0 ≤ ψ x) ∧ 0 ≤ U ∧
  ∀ (F : ℝ → ℂ), Measurable F → Integrable (fun u => ‖F u‖^2) →
    (∀ u, u ∉ Set.Icc (-L) L → F u = 0) → ∀ s : ℝ,
    freshCost a b ρ ψ T B h F s ≤ U * exp (-max (s-G) 0) * ∫ u, ‖F u‖^2

end Irregular
