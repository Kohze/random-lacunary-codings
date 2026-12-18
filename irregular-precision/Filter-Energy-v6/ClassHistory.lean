import CappedInnovation

open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {Ω κ A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- A past-dependent incoming density, cap and likelihood field evaluated
    on a separate stream of reference letters. -/
theorem class_cut_measurable {f : Ω → ℝ → ℝ} {L : Ω → ℝ → ℕ → A → ℝ}
    {b : Ω → ℕ → ℝ} (hf : Measurable (Function.uncurry f))
    (hl : ∀ j, Measurable fun z : (Ω × ℝ) × A => L z.1.1 z.1.2 j z.2)
    (hb : ∀ j, Measurable fun ω => b ω j) (s t : ℕ) :
    Measurable fun z : (Ω × (ℕ → A)) × ℝ =>
      cutDensity (f z.1.1) (L z.1.1) s t (b z.1.1) (z.2,z.1.2) := by
  let H := fun (j : ℕ) (z : (Ω × (ℕ → A)) × ℝ) =>
    through (L z.1.1) s j (z.2,z.1.2)
  have hm (j : ℕ) : Measurable (H j) :=
    (through_measurable (L:=fun v : Ω × ℝ => L v.1 v.2) hl s j).comp
      (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst))
  let E := ⋂ j ∈ Icc s t, {z : (Ω × (ℕ → A)) × ℝ | H j z ≤ exp (b z.1.1 j)}
  have he : MeasurableSet E := MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_le (hm j) (Real.measurable_exp.comp
      ((hb j).comp (measurable_fst.comp measurable_fst)))
  have hd : (fun z : (Ω × (ℕ → A)) × ℝ =>
      cutDensity (f z.1.1) (L z.1.1) s t (b z.1.1) (z.2,z.1.2)) =
      E.indicator (fun z => f z.1.1 z.2 * H t z) := by
    ext z
    simp [cutDensity,Set.indicator,survived,E,H]
  rw [hd]
  exact ((hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
    (hm t)).indicator he

variable [Countable A] [MeasurableSingletonClass A]
    {a b R G U : ℝ} {ρ ψ : ℝ → ℝ} {T : Finset κ} {D : κ → Set ℝ} {h : ℝ → ℂ}

/-- Integrate over the incoming history and a separate product stream of
    reference letters. The class threshold r is fixed before the letters.
    The fresh multiplier and next reset bin have the law in freshCost. -/
theorem class_history (hc : FreshBound a b ρ ψ T D h R G U)
    (μ : Measure Ω) [SFinite μ]
    (p : ℕ → Measure A) [∀ j, IsProbabilityMeasure (p j)]
    {s t : ℕ} (hst : s ≤ t) (V : Ω → ℕ → ℝ) (B : Ω → ℝ) (r : ℝ)
    (hv : ∀ j, Measurable fun ω => V ω j) (hB : Measurable B)
    (L : Ω → ℝ → ℕ → A → ℝ)
    (hl : ∀ j, Measurable fun z : (Ω × ℝ) × A => L z.1.1 z.1.2 j z.2)
    (hn : ∀ ω u, ∀ j ∈ Icc s t, ∀ y, 0 ≤ L ω u j y)
    (hi : ∀ ω u, ∀ j ∈ Icc s t, Integrable (L ω u j) (p j))
    (hm : ∀ ω u, ∀ j ∈ Icc s t, (∫ y, L ω u j y ∂p j) ≤ 1)
    {f : Ω → ℝ → ℝ} (hf : ∀ ω u, 0 ≤ f ω u) (hfm : Measurable (Function.uncurry f))
    (hf₂ : Integrable (fun z : Ω × ℝ => f z.1 z.2 ^ 2) (μ.prod volume))
    (hz : ∀ ω u, u ∉ Set.Icc (-R) R → f ω u = 0) :
    let F := fun (ω : Ω) (x : ℕ → A) (u : ℝ) =>
      (cutDensity (f ω) (L ω) s t (prefixCap (V ω) G (B ω) r) (u,x) : ℂ)
    let Z := fun ω x => freshCost a b ρ ψ T D h (F ω x) (V ω t)
    Integrable (Function.uncurry Z) (μ.prod (Measure.infinitePi p)) ∧
    Integrable (fun ω => ∫ x, Z ω x ∂Measure.infinitePi p) μ ∧
    (∫ ω, ∫ x, Z ω x ∂Measure.infinitePi p ∂μ) ≤ U * exp r * ∫ ω, ∫ u, f ω u ^ 2 ∂volume ∂μ := by
  intro F Z
  let P := Measure.infinitePi p
  have hp (j : ℕ) : Measurable fun ω => prefixCap (V ω) G (B ω) r j :=
    (((hv j).sub hB).sub measurable_const).min
      (measurable_const.add (((hv j).sub measurable_const).max measurable_const))
  have hF : Measurable (Function.uncurry (fun z : Ω × (ℕ → A) => F z.1 z.2)) :=
    Complex.measurable_ofReal.comp (class_cut_measurable
      (b:=fun ω => prefixCap (V ω) G (B ω) r) hfm hl hp s t)
  have hZ : Measurable (Function.uncurry Z) :=
    fresh_measurable a b T D hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hF ((hv t).comp measurable_fst)
  have hpos (ω x) : 0 ≤ Z ω x :=
    fresh_nonneg _ _ _ _ _ _ _ hc.2.2.2.2.1 hc.2.2.2.2.2.1
  have hpt : ∀ᵐ ω ∂μ, Integrable (Z ω) P ∧
      (∫ x, Z ω x ∂P) ≤ U * exp r * ∫ u, f ω u ^ 2 := by
    filter_upwards [hf₂.prod_right_ae] with ω hω
    exact capped_innovation hc p hst (V ω) (B ω) r (L ω)
      (fun j => (hl j).comp ((measurable_prodMk_left.comp measurable_fst).prodMk measurable_snd))
      (hn ω) (hi ω) (hm ω) (hf ω) (hfm.comp measurable_prodMk_left) hω (hz ω)
  have hb := hf₂.integral_prod_left.const_mul (U * exp r)
  have hc' : Integrable (fun ω => ∫ x, Z ω x ∂P) μ := by
    refine hb.mono' (hZ.stronglyMeasurable.integral_prod_right' (ν:=P)).aestronglyMeasurable ?_
    filter_upwards [hpt] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (hpos ω))]
    exact hw.2
  refine ⟨?_,hc',?_⟩
  · apply (integrable_prod_iff hZ.aestronglyMeasurable).mpr
    refine ⟨hpt.mono fun _ h' => h'.1,?_⟩
    have he (ω x) : ‖Z ω x‖ = Z ω x := abs_of_nonneg (hpos ω x)
    change Integrable (fun ω => ∫ x, ‖Z ω x‖ ∂P) μ
    simp only [he]
    exact hc'
  rw [← integral_const_mul]
  exact integral_mono_ae hc' hb (hpt.mono fun _ h' => h'.2)

end Irregular
