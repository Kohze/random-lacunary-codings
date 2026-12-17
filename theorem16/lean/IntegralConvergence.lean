import CapControl
import FiniteLikelihood
import SuffixLimit
import GridOscillation

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace Lacunary

/-- Conditions still to be supplied by the likelihood and mark-count
arguments at one exact environment. Ω' carries the source and channel
randomness of the modified experiment. -/
structure CapEstimates {A : Type*} [MeasurableSpace A]
    (M P : Measure (ℕ → A)) (Ω' : Type*) [MeasurableSpace Ω'] where
  law : Measure Ω'
  prob : IsProbabilityMeasure law
  F : Ω' → ℕ → ℝ
  S : ℕ → ℝ
  H : ℕ → ℝ
  r : ℕ → ℝ
  slack : ℕ → ℝ
  χ : ℝ
  meas : ∀ t, Measurable (fun ω => F ω t)
  drift : 0 < χ
  count : ∀ᶠ n in atTop, H n ≤ (n:ℝ)
  growth : Monotone r
  walk : ∀ᶠ t in atTop, χ * t - r t ≤ S t
  info : ∀ᵐ ω ∂law, ∀ᶠ t in atTop, |F ω t - χ * ((t:ℝ) - H t)| ≤ r t
  marks : ∀ᶠ t in atTop, 3 * r t + slack t ≤ χ * H t
  prefixes : ∀ᶠ n in atTop, Nonempty
    (PrefixEstimates (M.map (fun x i => x (n+i))) P
      (law.real {ω | ∃ t ≥ n, S t - slack t < F ω t - F ω n}) (1/((n:ℝ)+1)))

/-- The three record-law conclusions of the convergence branch. -/
def TrivialRecord {A : Type*} [mA : MeasurableSpace A] (Q P : Measure (ℕ → A)) : Prop :=
  Q ≪ P ∧
  (∀ s : Set (ℕ → A), MeasurableSet[limsup (fun i : ℕ =>
    MeasurableSpace.comap (fun y : ℕ → A => y i) mA) atTop] s → Q s = 0 ∨ Q s = 1) ∧
  Tendsto (fun n : ℕ => eventVariation (Q.map (fun x i => x (n+i))) P) atTop (𝓝 0)

/-- Conditional reduction of the convergent integral test. This statement
does not construct the marked experiment or prove the local estimates. -/
theorem integral_convergence_branch
    {Ω Ω' C Ξ A : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace C] [MeasurableSpace Ξ]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {w : ℝ → ℝ} {a : ℝ}
    (G : PrecisionGrid (logWindow w) a) (hw : Continuous w)
    (F : ℕ → ℕ → Set Ω) (Q : ℕ → ℕ → ℝ) (K : ℝ)
    (hF : ∀ i j, j < G.m i → μ.real (F i j) * Real.exp (Q i j) ≤ 2)
    (hQ : ∀ i j, j < G.m i → logWindow w (G.y i j) - K ≤ Q i j)
    (ν : Measure C) (κ : C → Measure Ω) (hκ : AEMeasurable κ ν)
    (hprior : ν.bind κ ≪ μ)
    (p : Measure A) [IsProbabilityMeasure p] (hp : ∀ x, p {x} ≠ 0)
    (M : Ω → Measure (ℕ → A)) [∀ ω, IsProbabilityMeasure (M ω)] (hM : Measurable M)
    (hest : ∀ᵐ ω ∂μ, (∀ᶠ i in atTop, ∀ j < G.m i, ω ∉ F i j) →
      Nonempty (CapEstimates (M ω) (Measure.infinitePi (fun _ : ℕ => p)) Ω'))
    (ρ : C → Measure Ξ) [∀ c, IsProbabilityMeasure (ρ c)] (Y Y' : C → Ξ → ℕ → A)
    (hy : ∀ c, Measurable (Y c)) (hy' : ∀ c, Measurable (Y' c))
    (hm : ∀ᵐ c ∂ν, (ρ c).map (Y' c) = (κ c).bind M)
    (he : ∀ᵐ c ∂ν, ∀ᵐ x ∂ρ c, Y c x =ᶠ[atTop] Y' c x)
    (h : IntegrableOn (rate (logWindow w)) (Ioi a)) :
    ∀ᵐ c ∂ν, TrivialRecord ((ρ c).map (Y c)) (Measure.infinitePi (fun _ : ℕ => p)) := by
  have hb : Continuous (logWindow w) :=
    continuous_iff_continuousAt.mpr fun x => (logWindow_derivative hw x).continuousAt
  have hv : ∀ᵐ ω ∂μ, (∀ᶠ i in atTop, ∀ j < G.m i, ω ∉ F i j) →
      Tendsto (fun n : ℕ => eventVariation ((M ω).map (fun x i => x (n+i)))
        (Measure.infinitePi (fun _ : ℕ => p))) atTop (𝓝 0) := by
    filter_upwards [hest] with ω ho
    intro hh
    obtain ⟨e⟩ := ho hh
    let := e.prob
    refine suffix_limit_from_cap e.law _ _ e.F e.meas e.S e.H e.r e.slack e.χ
      e.drift e.count e.growth e.walk e.info e.marks _ inverse_budget_limit ?_
    filter_upwards [e.prefixes] with n hn
    obtain ⟨L⟩ := hn
    let drop (x : ℕ → A) (i : ℕ) := x (n+i)
    have hm' : Measurable drop := measurable_pi_iff.mpr fun i => measurable_pi_apply (n+i)
    let : IsProbabilityMeasure ((M ω).map drop) := by
      constructor
      rw [Measure.map_apply hm' MeasurableSet.univ, preimage_univ, measure_univ]
    exact finite_likelihood_variation ((M ω).map drop) _ e.law _ n L
  have ha := precision_ac_at_bins μ G hb.continuousOn F Q K hF hQ ν κ hκ hprior
    p hp M hM hv ρ Y Y' hy hy' hm he h
  filter_upwards [ha] with c hc
  let : IsProbabilityMeasure ((ρ c).map (Y c)) := by
    constructor
    rw [Measure.map_apply (hy c) MeasurableSet.univ, preimage_univ, measure_univ]
  refine ⟨hc,?_,suffix_tv_of_ac p hc⟩
  intro s hs
  obtain ⟨hs',hinv⟩ := mem_tail_iff_invariant.mp hs
  exact ac_invariant_zero_one (fun _ : ℕ => p) hc hs' hinv

end Lacunary
