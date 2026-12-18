import ProductLikelihood

open MeasureTheory Finset Real
noncomputable section
namespace Irregular

variable {A U : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- At fixed incoming coordinate the surviving product is dominated
    both by the uncut product and by the deterministic cap. -/
theorem letter_one_copy (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    (T : Finset ℕ) (L : ℕ → A → ℝ) (hn : ∀ j ∈ T, ∀ a, 0 ≤ L j a)
    (hi : ∀ j ∈ T, Integrable (L j) (p j)) (hm : ∀ j ∈ T, (∫ a, L j a ∂p j) ≤ 1)
    {h : (ℕ → A) → ℝ} (hh : Measurable h)
    {f c : ℝ} (hf : 0 ≤ f)
    (hc : ∀ x, 0 ≤ h x ∧ h x ≤ f * testLikelihood T L x ∧ h x ≤ f * exp c) :
    Integrable (fun x => h x ^ 2) (Measure.infinitePi p) ∧
    (∫ x, h x ^ 2 ∂Measure.infinitePi p) ≤ exp c * f^2 := by
  obtain ⟨_,hi',he⟩ := test_likelihood p T L hn hi hm
  have hd (x : ℕ → A) : h x ^ 2 ≤ exp c * f^2 * testLikelihood T L x := by
    obtain ⟨hz,ht,hb⟩ := hc x
    rw [sq]
    exact (mul_le_mul hb ht hz (mul_nonneg hf (exp_pos c).le)).trans_eq (by ring)
  have hu := hi'.const_mul (exp c * f^2)
  have hh' : Integrable (fun x => h x ^ 2) (Measure.infinitePi p) := by
    refine hu.mono' (hh.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h x))]
    exact hd x
  refine ⟨hh',(integral_mono hh' hu hd).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (by positivity) he

variable [MeasurableSpace U]

/-- Integrate out the letters before the latent coordinate. The hypotheses
    include no integrability or energy bound on the outgoing density. -/
theorem one_copy_energy (μ : Measure U) [SFinite μ]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    (T : Finset ℕ) (L : U → ℕ → A → ℝ)
    (hn : ∀ u, ∀ j ∈ T, ∀ a, 0 ≤ L u j a)
    (hi : ∀ u, ∀ j ∈ T, Integrable (L u j) (p j))
    (hm : ∀ u, ∀ j ∈ T, (∫ a, L u j a ∂p j) ≤ 1)
    {h : U × (ℕ → A) → ℝ} (hh : Measurable h)
    {f : U → ℝ} {c : ℝ} (hf : ∀ u, 0 ≤ f u) (hf₂ : Integrable (fun u => f u ^ 2) μ)
    (hc : ∀ u x, 0 ≤ h (u,x) ∧ h (u,x) ≤ f u * testLikelihood T (L u) x ∧
      h (u,x) ≤ f u * exp c) :
    Integrable (fun z => h z ^ 2) (μ.prod (Measure.infinitePi p)) ∧
    (∫ x, ∫ u, h (u,x) ^ 2 ∂μ ∂Measure.infinitePi p) ≤ exp c * ∫ u, f u ^ 2 ∂μ := by
  let P := Measure.infinitePi p
  let H := fun z => h z ^ 2
  have hH : StronglyMeasurable H := (hh.pow_const 2).stronglyMeasurable
  have ha (u : U) := letter_one_copy p T (L u) (hn u) (hi u) (hm u)
    (h:=fun x => h (u,x)) (hh.comp measurable_prodMk_left) (hf u) (c:=c) (hc u)
  have hint : Integrable (fun u => ∫ x, H (u,x) ∂P) μ := by
    refine (hf₂.const_mul (exp c)).mono' hH.integral_prod_right'.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x => sq_nonneg (h (u,x)))]
    exact (ha u).2
  have hj : Integrable H (μ.prod P) := by
    apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ fun u => (ha u).1,?_⟩
    have he (z) : ‖H z‖ = H z := by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h z))]
    simp only [he]
    exact hint
  refine ⟨hj,?_⟩
  have hswap := integral_integral_swap (f:=fun u x => h (u,x)^2) (μ:=μ) (ν:=P) hj
  rw [← hswap,← integral_const_mul]
  exact integral_mono hint (hf₂.const_mul _) (fun u => (ha u).2)

end Irregular
