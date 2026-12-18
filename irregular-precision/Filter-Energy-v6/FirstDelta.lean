import ReadingUnit
import Startup
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


open FilterChain
variable {ι Ω : Type*} [MeasurableSpace Ω] {t : ℕ}


def firstDelta (T : Test p q ι t) (r : Reading (p (t+1)) ι) (ψ : ℝ → ℝ)
    (F : Ω → ℝ → ℝ) (V : Ω → ℝ) (z : Ω × (ℝ × A)) :=
  let K := logBin ψ (fun j => {v | r.g v = j}) (r.g z.2.1)
  (∫ u, spread K (F z.1) u * T.W z.2.2 (exp (V z.1+u))) - 1

theorem first_delta_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Test p q ι t)
    (r : Reading (p (t+1)) ι) (hr : T.b = some r)
    {ψ : ℝ → ℝ} (hp : Measurable ψ) (hψ : Integrable ψ) (hp₀ : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc T.a T.c → ψ x = 0)
    (hl : p (t+1) = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {B R : ℝ} (hb : 0 ≤ B) (hw : ∀ y v, |T.W y v - 1| ≤ B)
    {F : Ω → ℝ → ℝ} (hf : Measurable (Function.uncurry F)) (hn : ∀ x u, 0 ≤ F x u)
    (hi : ∀ x, Integrable (F x)) (hm : ∀ x, (∫ u, F x u) = 1)
    (hj : Integrable (fun z => F z.1 z.2 ^ 2) (μ.prod volume))
    (hz : ∀ x u, u ∉ Set.Icc (-R) R → F x u = 0) {V : Ω → ℝ} (hv : Measurable V) (L : ℝ) :
    let P := μ.prod ((p (t+1)).prod (q (t+1)))
    Integrable (firstDelta T r ψ F V) P ∧
    (∫ z, |firstDelta T r ψ F V z| ∂P) ≤
      exp (-L/2) * (1 + T.D * exp R * ∫ z, F z.1 z.2 ^ 2 ∂μ.prod volume) +
        B * μ.real {x | V x < L} := by
  intro P
  obtain ⟨hu,he⟩ := startup μ T hb hw hf hn hi (fun x => (hm x).le) hj hz hv L
  have hn' : ∀ᵐ z ∂P, (p (t+1)).real {v | r.g v = r.g z.2.1} ≠ 0 :=
    (show MeasurePreserving (fun z => z.2.1) P (p (t+1)) from
      measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving.ae (reading_nonnull r)
  have heq : startChange T F V =ᵐ[P] firstDelta T r ψ F V := by
    filter_upwards [hn'] with z h
    have hg := reading_unit r T.ha hp hp₀ hs hl h
    have hk := bin_density_mass volume (logDensity_measurable hp) (logDensity_integrable hψ)
      (fun u => mul_nonneg (exp_pos _).le (hp₀ _))
      ((r.ht _ (r.hg z.2.1)).preimage Real.measurable_exp)
    have hf' : Measurable (F z.1) := hf.comp measurable_prodMk_left
    have hw' : Measurable (T.W z.2.2) := T.hw.comp measurable_prodMk_left
    obtain ⟨hsp,hse⟩ := spread_mass hk.1 hk.2.2.1 hg hf' (hi z.1)
    have hc := centered_mass hsp (L:=fun u => T.W z.2.2 (exp (V z.1+u)))
      (by fun_prop) (fun u => hw _ _)
    rw [hse,hm] at hc
    unfold startChange massChange
    rw [hr,reset_identity r T.ha hp hψ hp₀ hs hl hf' (hi z.1) hw' (hw _) _ _]
    exact hc
  rw [integral_congr_ae (heq.symm.mono fun z h => congrArg abs h)]
  exact ⟨hu.congr heq,he⟩

end Irregular
