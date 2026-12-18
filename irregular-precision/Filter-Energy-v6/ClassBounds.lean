import CutEnergy
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

/-- Simultaneous true budget and fixed-class test. The parameter r is
    deterministic, not a random class used to condition the incoming law. -/
def prefixCap (V : ℕ → ℝ) (G B r : ℝ) (j : ℕ) :=
  min (V j-B-(j:ℝ)^(1/3:ℝ)) (r + max (V j-G) 0)

variable {A U : Type*}

theorem cap_iff {L : U → ℕ → A → ℝ} {s t : ℕ} {z : U × (ℕ → A)}
    (V : ℕ → ℝ) (G B r : ℝ) (hp : ∀ i ∈ Icc s t, 0 < L z.1 i (z.2 i)) :
    z ∈ survived L s t (prefixCap V G B r) ↔
      ∀ j ∈ Icc s t,
        B + (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) - V j ≤ -(j:ℝ)^(1/3:ℝ) ∧
        (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) - max (V j-G) 0 ≤ r := by
  rw [survived_iff hp]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [prefixCap,le_min_iff]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

variable [MeasurableSpace A] [MeasurableSpace U] [Countable A] [MeasurableSingletonClass A]

def meanEnergy (μ : Measure U) (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    (h : U × (ℕ → A) → ℝ) :=
  ∫ x, ∫ u, h (u,x) ^ 2 ∂μ ∂Measure.infinitePi p

/-- Both one-copy bounds, with the masked correction and no restriction
    on the sign of r. -/
theorem capped_class_bounds (μ : Measure U) [SFinite μ]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    {s t : ℕ} (hst : s ≤ t) (V : ℕ → ℝ) (G B r : ℝ) (L : U → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : U × A => L z.1 j z.2)
    (hn : ∀ u, ∀ j ∈ Icc s t, ∀ a, 0 ≤ L u j a)
    (hi : ∀ u, ∀ j ∈ Icc s t, Integrable (L u j) (p j))
    (hm : ∀ u, ∀ j ∈ Icc s t, (∫ a, L u j a ∂p j) ≤ 1)
    {f : U → ℝ} (hf : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u ^ 2) μ) :
    let h := cutDensity f L s t (prefixCap V G B r)
    let E := ∫ u, f u ^ 2 ∂μ
    Integrable (fun z => h z ^ 2) (μ.prod (Measure.infinitePi p)) ∧
    exp (-max (V t-G) 0) * meanEnergy μ p h ≤ exp r * E ∧
    exp (-V t) * meanEnergy μ p h ≤ exp (-B-(t:ℝ)^(1/3:ℝ)) * E := by
  obtain ⟨hj,he⟩ := cut_energy μ p hst (prefixCap V G B r) L hl hn hi hm hf hfm hf₂
  have he₀ : 0 ≤ ∫ u, f u ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine ⟨hj,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ he₀
    exact exp_le_exp.mpr (by unfold prefixCap; linarith [min_le_right (V t-B-(t:ℝ)^(1/3:ℝ)) (r + max (V t-G) 0)])
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ he₀
  exact exp_le_exp.mpr (by unfold prefixCap; linarith [min_le_left (V t-B-(t:ℝ)^(1/3:ℝ)) (r + max (V t-G) 0)])

end Irregular
