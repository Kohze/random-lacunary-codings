import PrecisionWindows
import SuffixAC
import TailZero

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

/-- At each exact environment the modified likelihood is controlled by
a cap. The lower bound on the number of predictable marks absorbs the
walk fluctuations uniformly over all starting times in the tail. -/
theorem marked_likelihood_cap (S F H r slack : ℕ → ℝ) (χ : ℝ)
    (hχ : 0 < χ) (hcount : ∀ᶠ n in atTop, H n ≤ (n:ℝ))
    (hr : Monotone r)
    (hs : ∀ᶠ t in atTop, χ * t - r t ≤ S t)
    (hf : ∀ᶠ t in atTop, |F t - χ * ((t:ℝ) - H t)| ≤ r t)
    (hg : ∀ᶠ t in atTop, 3 * r t + slack t ≤ χ * H t) :
    ∀ᶠ n in atTop, ∀ t ≥ n, F t - F n ≤ S t - slack t := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.and (hf.and hg))
  filter_upwards [hcount,eventually_ge_atTop N] with n hn h
  intro t ht
  obtain ⟨hs',hf',hg'⟩ := hN t (h.trans ht)
  linarith [(abs_le.mp hf').2, (abs_le.mp (hN n h).2.1).1, hr ht,
    mul_le_mul_of_nonneg_left hn hχ.le]

/-- Joint-to-conditional step in the convergence branch. The window
inequality is for the original environment law μ. Conditional laws κ
are used only after establishing the almost sure conclusion. A coupling
at fixed bins need agree only eventually, with random last discrepancy. -/
theorem precision_ac_at_bins
    {Ω C Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Ξ]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B : ℝ → ℝ} {a : ℝ}
    (G : PrecisionGrid B a) (hB : ContinuousOn B (Ici a))
    (F : ℕ → ℕ → Set Ω) (Q : ℕ → ℕ → ℝ) (K : ℝ)
    (hF : ∀ i j, j < G.m i → μ.real (F i j) * Real.exp (Q i j) ≤ 2)
    (hQ : ∀ i j, j < G.m i → B (G.y i j) - K ≤ Q i j)
    (ν : Measure C) (κ : C → Measure Ω) (hκ : AEMeasurable κ ν)
    (hprior : ν.bind κ ≪ μ)
    (p : Measure A) [IsProbabilityMeasure p] (hp : ∀ x, p {x} ≠ 0)
    (M : Ω → Measure (ℕ → A)) (hM : Measurable M)
    (hv : ∀ᵐ ω ∂μ, (∀ᶠ i in atTop, ∀ j < G.m i, ω ∉ F i j) →
      Tendsto (fun n : ℕ => eventVariation ((M ω).map (fun x i => x (n+i)))
        (Measure.infinitePi (fun _ : ℕ => p))) atTop (𝓝 0))
    (ρ : C → Measure Ξ) (Y Y' : C → Ξ → ℕ → A)
    (hy : ∀ c, Measurable (Y c)) (hy' : ∀ c, Measurable (Y' c))
    (hm : ∀ᵐ c ∂ν, (ρ c).map (Y' c) = (κ c).bind M)
    (he : ∀ᵐ c ∂ν, ∀ᵐ x ∂ρ c, Y c x =ᶠ[atTop] Y' c x)
    (h : IntegrableOn (rate B) (Ioi a)) :
    ∀ᵐ c ∂ν, (ρ c).map (Y c) ≪ Measure.infinitePi (fun _ : ℕ => p) := by
  have hw := precision_convergence μ G hB F Q K hF hQ h
  have hd : ∀ᵐ ω ∂μ, M ω ≪ Measure.infinitePi (fun _ : ℕ => p) := by
    filter_upwards [hw,hv] with ω ho hb using ac_of_suffix_tv p hp (hb ho)
  have hc := Measure.ae_ae_of_ae_bind hκ (hprior.ae_le hd)
  filter_upwards [hc,hm,he] with c hcond heq ha
  refine finiteChange_ac (fun _ : ℕ => p) (fun _ => hp) (hy c) (hy' c) ha ?_
  rw [heq]
  exact mixture_ac hM.aemeasurable hcond

end Lacunary
