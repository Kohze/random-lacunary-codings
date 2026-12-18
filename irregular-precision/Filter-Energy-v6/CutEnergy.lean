import OneCopy

open MeasureTheory Finset Real
noncomputable section
namespace Irregular

variable {A U : Type*} [MeasurableSpace A]
    [MeasurableSpace U]

def through (L : U → ℕ → A → ℝ) (s j : ℕ) (z : U × (ℕ → A)) :=
  testLikelihood (Icc s j) (L z.1) z.2

def survived (L : U → ℕ → A → ℝ) (s t : ℕ) (b : ℕ → ℝ) :=
  {z | ∀ j ∈ Icc s t, through L s j z ≤ exp (b j)}

def cutDensity (f : U → ℝ) (L : U → ℕ → A → ℝ) (s t : ℕ) (b : ℕ → ℝ) :=
  (survived L s t b).indicator (fun z => f z.1 * through L s t z)

theorem through_measurable {L : U → ℕ → A → ℝ}
    (hl : ∀ j, Measurable fun z : U × A => L z.1 j z.2) (s t : ℕ) :
    Measurable (through L s t) := by
  refine Finset.measurable_fun_prod (Icc s t)
    (f:=fun j (z : U × (ℕ → A)) => L z.1 j (z.2 j)) ?_
  exact fun j _ => (hl j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem cut_measurable {f : U → ℝ} {L : U → ℕ → A → ℝ} (hf : Measurable f)
    (hl : ∀ j, Measurable fun z : U × A => L z.1 j z.2) (s t : ℕ) (b : ℕ → ℝ) :
    Measurable (cutDensity f L s t b) := by
  apply ((hf.comp measurable_fst).mul (through_measurable hl s t)).indicator
  have he : survived L s t b = ⋂ j ∈ Icc s t, {z | through L s j z ≤ exp (b j)} := by
    ext z
    simp [survived]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (through_measurable hl s j) measurable_const

omit [MeasurableSpace U] [MeasurableSpace A] in
/-- An online cap is exactly the logarithmic cutoff whenever the observed
    factors are positive. The product formulation also handles zero factors. -/
theorem survived_iff {L : U → ℕ → A → ℝ} {s t : ℕ} {b : ℕ → ℝ} {z : U × (ℕ → A)}
    (hp : ∀ i ∈ Icc s t, 0 < L z.1 i (z.2 i)) :
    z ∈ survived L s t b ↔
      ∀ j ∈ Icc s t, (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) ≤ b j := by
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have he : exp (∑ i ∈ Icc s j, log (L z.1 i (z.2 i))) = through L s j z := by
    rw [exp_sum]
    exact prod_congr rfl fun i hi => exp_log (hp i (mem_Icc.mpr
      ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (mem_Icc.mp hj).2⟩))
  rw [← he,exp_le_exp]

variable [Countable A] [MeasurableSingletonClass A]

/-- A true finite-block prefix filter with input fixed before sampling its
    independent letters. The cutoff is imposed at every date, including t. -/
theorem cut_energy (μ : Measure U) [SFinite μ]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    {s t : ℕ} (hst : s ≤ t) (b : ℕ → ℝ) (L : U → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : U × A => L z.1 j z.2)
    (hn : ∀ u, ∀ j ∈ Icc s t, ∀ a, 0 ≤ L u j a)
    (hi : ∀ u, ∀ j ∈ Icc s t, Integrable (L u j) (p j))
    (hm : ∀ u, ∀ j ∈ Icc s t, (∫ a, L u j a ∂p j) ≤ 1)
    {f : U → ℝ} (hf : ∀ u, 0 ≤ f u) (hfm : Measurable f)
    (hf₂ : Integrable (fun u => f u ^ 2) μ) :
    Integrable (fun z => cutDensity f L s t b z ^ 2) (μ.prod (Measure.infinitePi p)) ∧
    (∫ x, ∫ u, cutDensity f L s t b (u,x) ^ 2 ∂μ ∂Measure.infinitePi p) ≤
      exp (b t) * ∫ u, f u ^ 2 ∂μ := by
  refine one_copy_energy μ p (Icc s t) L hn hi hm (cut_measurable hfm hl s t b) hf hf₂ ?_
  intro u x
  have hp : 0 ≤ f u * testLikelihood (Icc s t) (L u) x :=
    mul_nonneg (hf u) (prod_nonneg fun j hj => hn u j hj _)
  unfold cutDensity
  by_cases h : (u,x) ∈ survived L s t b
  · rw [Set.indicator_of_mem h]
    exact ⟨hp,le_rfl,mul_le_mul_of_nonneg_left (h t (mem_Icc.mpr ⟨hst,le_rfl⟩)) (hf u)⟩
  rw [Set.indicator_of_notMem h]
  exact ⟨le_rfl,hp,mul_nonneg (hf u) (exp_pos _).le⟩

end Irregular
