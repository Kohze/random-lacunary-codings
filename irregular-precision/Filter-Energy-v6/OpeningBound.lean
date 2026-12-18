import FirstDelta
import RetentionRecursion
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]

namespace FilterChain
variable {ι : Type*} (d : FilterChain p q κ)

theorem opening_measurable : Measurable d.opening := by
  have h : Measurable (fun z : (Scales × Letters A) × ℝ =>
      d.initial.f z.1.1 z.1.2 z.2 * (d.block 0).L z.1.1 z.2 (d.s 0) (z.1.2 (d.s 0))) :=
    (d.initial.joint.comp (show Measurable (fun z : (Scales × Letters A) × ℝ =>
      ((z.1.1,z.2),z.1.2)) by fun_prop)).mul (((d.block 0).hl (d.s 0)).comp
        (show Measurable (fun z : (Scales × Letters A) × ℝ =>
          ((z.1.1,z.2),z.1.2 (d.s 0))) by fun_prop))
  exact h.stronglyMeasurable.integral_prod_right'.measurable.sub measurable_const

theorem opening_bound {t : ℕ} (ht : d.s 0 = t+1)
    (T : Test p q ι t) (r : Reading (p (t+1)) ι) (hr : T.b = some r)
    {ψ : ℝ → ℝ} (hp : Measurable ψ) (hψ : Integrable ψ) (hp₀ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc T.a T.c → ψ x = 0)
    (hl : p (t+1) = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {B R : ℝ} (hb : 0 ≤ B) (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {F : Scales × Letters A → ℝ → ℝ} (hf : Measurable (Function.uncurry F))
    (hn : ∀ x u, 0 ≤ F x u) (hi : ∀ x, Integrable (F x)) (hm : ∀ x, (∫ u, F x u) = 1)
    (hj : Integrable (fun z => F z.1 z.2 ^ 2) ((recordLaw p q).prod volume))
    (hz : ∀ x u, u ∉ Set.Icc (-R) R → F x u = 0)
    {V : Scales × Letters A → ℝ} (hv : Measurable V)
    (he : ∀ w : Scales × Letters A, ∀ a y,
      d.initial.f (Function.update w.1 (t+1) a) (Function.update w.2 (t+1) y) =
        spread (logBin ψ (fun j => {v | r.g v = j}) (r.g a)) (F w))
    (hL : ∀ w : Scales × Letters A, ∀ a u y,
      (d.block 0).L (Function.update w.1 (t+1) a) u (t+1) y =
        T.W y (exp (V w+u))) (L : ℝ) :
    Integrable d.opening (recordLaw p q) ∧
    (∫ w, |d.opening w| ∂recordLaw p q) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ z, F z.1 z.2 ^ 2 ∂(recordLaw p q).prod volume) +
        B * (recordLaw p q).real {x | V x < L} := by
  obtain ⟨hu,hb'⟩ := first_delta_bound (recordLaw p q) T r hr hp hψ hp₀ hs hl hb hw
    hf hn hi hm hj hz hv L
  let P := (recordLaw p q).prod ((p (t+1)).prod (q (t+1)))
  let g := fun z : (Scales × Letters A) × (ℝ × A) =>
    (Function.update z.1.1 (t+1) z.2.1, Function.update z.1.2 (t+1) z.2.2)
  have hg : MeasurePreserving g P (recordLaw p q) := pair_refresh p q _
  have e : d.opening ∘ g = firstDelta T r ψ F V := by
    funext z
    simp only [Function.comp_apply,opening,g,ht,Function.update_self,he z.1,hL z.1,firstDelta]
  constructor
  · rw [← hg.map_eq, integrable_map_measure d.opening_measurable.aestronglyMeasurable
      hg.measurable.aemeasurable,e]
    exact hu
  have ha : Measurable (fun w => |d.opening w|) := by
    simp_rw [← Real.norm_eq_abs]
    exact d.opening_measurable.norm
  have hh := integral_map (μ:=P) hg.measurable.aemeasurable ha.aestronglyMeasurable
  rw [hg.map_eq] at hh
  rw [hh]
  simpa only [← e,Function.comp_apply] using hb'

end FilterChain
end Irregular
