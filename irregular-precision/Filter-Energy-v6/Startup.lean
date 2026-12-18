import FirstCost
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


open FilterChain
variable {ι Ω : Type*} [MeasurableSpace Ω] {t : ℕ}

def startChange (T : Test p q ι t) (F : Ω → ℝ → ℝ) (V : Ω → ℝ)
    (z : Ω × (ℝ × A)) := massChange T.b (F z.1) T.W (V z.1) z.2.1 z.2.2

/-- Conditional startup cost integrated over the past law. The exceptional
    set is measured under precisely that law. -/
theorem startup (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Test p q ι t)
    {B R : ℝ} (hb : 0 ≤ B) (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {F : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry F)) (hn : ∀ x u, 0 ≤ F x u)
    (hi : ∀ x, Integrable (F x)) (hm : ∀ x, (∫ u, F x u) ≤ 1)
    (hj : Integrable (fun z => F z.1 z.2 ^ 2) (μ.prod volume))
    (hz : ∀ x u, u ∉ Set.Icc (-R) R → F x u = 0) {V : Ω → ℝ} (hv : Measurable V) (L : ℝ) :
    let P := μ.prod ((p (t+1)).prod (q (t+1)))
    Integrable (startChange T F V) P ∧
    (∫ z, |startChange T F V z| ∂P) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ z, F z.1 z.2 ^ 2 ∂μ.prod volume) +
        B * μ.real {x | V x < L} := by
  intro P
  have hmz : Measurable (startChange T F V) := change_measurable T.b
    (F:=fun z : Ω × (ℝ × A) => F z.1)
    (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) T.hw
    (hv.comp measurable_fst) (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd)
  have hu : Integrable (startChange T F V) P := by
    refine (integrable_const B).mono' hmz.aestronglyMeasurable ?_
    filter_upwards with z
    exact read_bound _ hb (scalar_response_bound hb (hn z.1) (hi z.1) (hm z.1)
      (hw z.2.2) (V z.1)) _
  refine ⟨hu,?_⟩
  let E := {x | V x < L}
  have hE : MeasurableSet E := measurableSet_lt hv measurable_const
  have h₁ := ((integrable_const (μ:=μ) (1:ℝ)).add
    (hj.integral_prod_left.const_mul (T.D * exp R))).const_mul (exp (-L/2))
  have h₂ := (integrable_const (μ:=μ) B).indicator hE
  rw [integral_prod _ hu.abs]
  refine (integral_mono_ae hu.abs.integral_prod_left (h₁.add h₂) ?_).trans_eq ?_
  · filter_upwards [hj.prod_right_ae] with x hx
    have h := first_cost T hb hw (f:=F x) (hf.comp measurable_prodMk_left)
      (hn x) (hi x) (hm x) hx (hz x) (V x) L
    simpa only [Pi.add_apply,Set.indicator,E,Set.mem_ofPred_eq,startChange] using h
  rw [integral_add' h₁ h₂,integral_const_mul,integral_add' (integrable_const _)
    (hj.integral_prod_left.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,← integral_prod _ hj,integral_indicator hE,setIntegral_const,smul_eq_mul]
  rw [mul_comm (μ.real E)]
  
end Irregular
