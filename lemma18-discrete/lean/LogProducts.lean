import DiscreteLemma18
open Real Filter MeasureTheory ProbabilityTheory
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : ℕ → Ω → ℝ} {a b χ τ : ℝ}

def centeredLogProduct (A : ℕ → Ω → ℝ) (χ : ℝ) (ω : Ω) (j : ℕ) : ℝ :=
  log (∏ i ∈ Finset.range j, A i ω) - χ * j

/-- The multiplier numbered 1 in the paper has index 0 here. -/
theorem standardize_scales (ha : 0 < a) (hτ : 0 < τ)
    (hm : ∀ i, Measurable (A i)) (hi : iIndepFun A P)
    (hs : ∀ i, ∀ᵐ ω ∂P, A i ω ∈ Set.Icc a b)
    (hχ : ∀ i, ∫ ω, log (A i ω) ∂P = χ)
    (hv : ∀ i, Var[fun ω => log (A i ω); P] = τ^2) :
    ∃ (Z : ℕ → Ω → ℝ) (R : ℝ), StandardWalk P Z R ∧
      P.map (centeredLogProduct A χ) =
        P.map (fun ω j => τ * ∑ i ∈ Finset.range j, Z i ω) := by
  let Z (i : ℕ) (ω : Ω) := (log (A i ω) - χ)/τ
  let B := |log a| + |log b| + 1
  have hB : 0 < B := by unfold B; positivity
  have bound (i : ℕ) : ∀ᵐ ω ∂P, |log (A i ω)| ≤ B := by
    filter_upwards [hs i] with ω h
    unfold B
    have l := log_le_log ha h.1
    have u := log_le_log (ha.trans_le h.1) h.2
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (log a),abs_nonneg (log b),
      neg_abs_le (log a),le_abs_self (log b)]
  refine ⟨Z,(B+|χ|)/τ,⟨by positivity,?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun i => ((hm i).log.sub measurable_const).div_const τ
  · exact hi.comp (fun _ x => (log x - χ)/τ)
      (fun _ => (measurable_id.log.sub measurable_const).div_const τ)
  · intro i
    filter_upwards [bound i] with ω h
    unfold Z
    rw [abs_div,abs_of_pos hτ]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h le_rfl)) hτ.le
  · intro i
    have hint : Integrable (fun ω => log (A i ω)) P := by
      apply (integrable_const B).mono' (hm i).log.aestronglyMeasurable
      simpa only [Real.norm_eq_abs] using bound i
    unfold Z
    rw [integral_div,integral_sub hint (integrable_const _),hχ i]
    simp
  · intro i
    have h := hv i
    rw [variance_eq_integral (hm i).log.aemeasurable,hχ i] at h
    simp only [Z,div_pow,integral_div,h,div_self (pow_ne_zero 2 hτ.ne')]
  · apply Measure.map_congr
    filter_upwards [ae_all_iff.mpr hs] with ω hω
    funext j
    have hp (i : ℕ) (_ : i ∈ Finset.range j) : A i ω ≠ 0 := (ha.trans_le (hω i).1).ne'
    simp only [centeredLogProduct,log_prod hp,Z,← Finset.sum_div,
      mul_div_cancel₀ _ hτ.ne',Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul]
    ring

/-- Lemma 18 for independent compactly supported positive scales with common
logarithmic mean and variance. No density hypothesis is required. -/
theorem lemma18_scales (ha : 0 < a) (hτ : 0 < τ)
    (hm : ∀ i, Measurable (A i)) (hi : iIndepFun A P)
    (hs : ∀ i, ∀ᵐ ω ∂P, A i ω ∈ Set.Icc a b)
    (hχ : ∀ i, ∫ ω, log (A i ω) ∂P = χ)
    (hv : ∀ i, Var[fun ω => log (A i ω); P] = τ^2)
    {w w' : ℝ → ℝ} {c C K c₀ : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hw : ∀ᶠ x in atTop, c₀ * log x ≤ w x ∧ w x ≤ C * log x ∧
      HasDerivAt w (w' x) x ∧ |w' x| ≤ C*x^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℝ in atTop, ∀ r₁ r₂ : ℝ,
      c ≤ r₁ → c ≤ r₂-r₁ → r₂ ≤ 1 → ∀ e : ℕ → ℝ,
      (∀ j, |e j| ≤ K/log (log N)) →
      |(P.map (centeredLogProduct A χ)).real (avoidBoundary w τ N r₁ r₂ e) /
        exp (-windowIntegral w N r₁ r₂) - 1| < δ := by
  obtain ⟨Z,R,W,h⟩ := standardize_scales ha hτ hm hi hs hχ hv
  rw [h]
  exact lemma18 W hτ hc hK hc₀ hC hw

end Lacunary
