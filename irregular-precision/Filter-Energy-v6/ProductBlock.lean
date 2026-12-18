import LinearClass
import RandomSpread
import ClassMajorant
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {s n : ℕ} {hsn : s ≤ n} {r : ℤ}

/-- A single common experiment. The only numerical innovation hypothesis
    left is a bound on the integral of its square. Its integrability is
    established separately, so the bound cannot use a default zero value. -/
theorem product_block (μ : Measure Ω) [SFinite μ] (P : Ω → ClassPath A hsn r)
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] {D J : ℝ}
    (hd : ∀ ω, (P ω).D ≤ D)
    (hk : ∀ ω, Integrable (P ω).K) (hk₁ : ∀ ω, (∫ u, (P ω).K u) ≤ 1)
    (hm : ∀ ω, ∀ j ∈ Ico s n, ∀ u, (∫ y, (P ω).L u (j+1) y ∂q (j+1)) ≤ 1)
    (ha : Measurable fun v : Ω × ℝ => spread (P v.1).K (P v.1).f v.2)
    (hf : Integrable (fun ω => ∫ u, (P ω).f u ^ 2) μ) :
    let ν := (μ.prod (volume : Measure ℝ)).prod (Measure.infinitePi q)
    let W := fun z : (Ω × ℝ) × (ℕ → A) => ({P z.1.1 with z := z.1.2}).readWord z.2
    let U := fun j z => (W z).level j
    let Z := fun j z => (W z).delta j
    let Y := fun z => (W z).output
    (∀ j, Measurable (U j)) → (∀ j, Measurable (Z j)) → Measurable Y →
    (∀ j ∈ Ico s n, (∫ z, Z j z ^ 2 ∂ν) ≤ J) →
    (∀ j ∈ Ico s n, Integrable (fun z => Z j z ^ 2) ν) ∧
    Integrable (fun z => Y z ^ 2) ν ∧
    (∫ z, Y z ^ 2 ∂ν) ≤ D^2 * (∫ ω, ∫ u, (P ω).f u ^ 2 ∂volume ∂μ) +
      ((n-s:ℕ):ℝ)*J := by
  intro ν W U Z Y hu hz hy hj
  let H := fun v : Ω × ℝ => spread (P v.1).K (P v.1).f v.2 ^ 2
  obtain ⟨hh,he⟩ := random_spread μ P hk hk₁ ha hf
  have hg : Integrable (fun z => H z.1) ν := hh.comp_fst (Measure.infinitePi q)
  have hi (j : ℕ) (h : j ∈ Ico s n) : Integrable (fun z => Z j z ^ 2) ν := by
    refine (hg.const_mul ((D^(Icc s j).card * (D+1))^2)).mono'
      ((hz j).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (W z).delta_majorant (hd z.1.1) h
  have hb : Integrable (fun z => U s z ^ 2) ν := by
    refine (hg.const_mul (D^2)).mono' ((hu s).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (W z).start_majorant (hd z.1.1)
  refine ⟨hi,linear_class (μ.prod volume) (fun v : Ω × ℝ => {P v.1 with z := v.2})
    q (fun v => hm v.1) hu hz hy hb ?_ hi hj⟩
  apply (integral_mono hb (hg.const_mul (D^2)) (fun z =>
    (W z).start_majorant (hd z.1.1))).trans
  unfold ν
  rw [integral_const_mul,integral_fun_fst,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

end Irregular
