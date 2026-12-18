import IntegrateSquare
import Reading

open MeasureTheory Real Finset
noncomputable section
namespace Irregular
variable {A Ω κ : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    {m : Measure ℝ} [IsProbabilityMeasure m]

def massChange (b : Option (Reading m κ)) (f : ℝ → ℝ) (W : A → ℝ → ℝ)
    (s : ℝ) (a : ℝ) (y : A) :=
  readResponse b (scalarResponse f (W y) s) a

theorem change_measurable (b : Option (Reading m κ))
    {F : Ω → ℝ → ℝ} {W : A → ℝ → ℝ} {V : Ω → ℝ} {x : Ω → ℝ} {y : Ω → A}
    (hf : Measurable (Function.uncurry F)) (hw : Measurable (Function.uncurry W))
    (hv : Measurable V) (hx : Measurable x) (hy : Measurable y) :
    Measurable fun z => massChange b (F z) W (V z) (x z) (y z) := by
  let H := fun (z : Ω) a => scalarResponse (F z) (W (y z)) (V z) a
  have hm : Measurable (Function.uncurry H) := by
    have h : Measurable fun w : (Ω × ℝ) × ℝ =>
        F w.1.1 w.2 * (W (y w.1.1) (exp (V w.1.1 + w.2) * w.1.2) - 1) :=
      (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        ((hw.comp (((hy.comp measurable_fst).comp measurable_fst).prodMk
          ((Real.measurable_exp.comp
            (((hv.comp measurable_fst).comp measurable_fst).add measurable_snd)).mul
              (measurable_snd.comp measurable_fst)))).sub measurable_const)
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  exact (read_measurable b hm).comp (measurable_id.prodMk hx)

/-- One multiplier and one letter, averaged separately with the same
    bound at a revealed step and at a reset. -/
theorem change_bound (b : Option (Reading m κ)) (q : Measure A) [IsProbabilityMeasure q]
    {a c R D : ℝ} {ρ f : ℝ → ℝ} {W : A → ℝ → ℝ}
    (ha : 0 < a) (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a c)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hf : Measurable f) (hi : Integrable (fun u => f u ^ 2))
    (hz : ∀ u, u ∉ Set.Icc (-R) R → f u = 0)
    (hw : Measurable (Function.uncurry W))
    (ho : ∀ᵐ y ∂q, OscillationBound a c ρ (fun v => ((W y v-1:ℝ):ℂ)) D)
    (s : ℝ) :
    let Z := fun z : ℝ × A => massChange b f W s z.1 z.2
    Integrable (fun z => Z z^2) (m.prod q) ∧
    (∫ z, Z z^2 ∂m.prod q) ≤ D * exp R * ∫ u, (exp (-s/2)*f u)^2 := by
  intro Z
  let B := D * exp R * ∫ u, (exp (-s/2)*f u)^2
  have hZ : Measurable Z := change_measurable b (F:=fun _ : ℝ × A => f)
    (hf.comp measurable_snd) hw measurable_const measurable_fst measurable_snd
  have hs : ∀ᵐ y ∂q, Integrable (fun x => Z (x,y)^2) m ∧
      (∫ x, Z (x,y)^2 ∂m) ≤ B := by
    filter_upwards [ho] with y hy
    have hR : Measurable (scalarResponse f (W y) s) := by
      have hwy : Measurable (W y) := hw.comp measurable_prodMk_left
      have h : Measurable fun w : ℝ × ℝ => f w.2 * (W y (exp (s+w.2)*w.1)-1) := by fun_prop
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    obtain ⟨hj,hb⟩ := scalar_innovation m ha hr hn hm hf hi hz hy s
    obtain ⟨hu,he⟩ := read_square b hR hj
    exact ⟨hu,he.trans hb⟩
  obtain ⟨hj,hb⟩ := integrate_square q m (hZ.comp measurable_swap) (integrable_const B) hs
  have h : Integrable (fun z => Z z^2) (m.prod q) := hj.swap
  refine ⟨h,?_⟩
  rw [← integral_prod_swap]
  simpa only [B,Function.comp_apply,integral_const,probReal_univ,one_smul] using hb

end Irregular
