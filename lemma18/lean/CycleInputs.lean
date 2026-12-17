import CycleProbability
import CycleClock
import ScaleTail

open MeasureTheory ProbabilityTheory Set Real Finset Filter
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : CycleWindow} {A : CycleExperiment P G}

/-- Inputs from a regenerative construction. These facts must hold on
the same extension as the walk. Marginal independence between the
durations and maxima of a single cycle is neither required nor used. -/
structure Regeneration (A : CycleExperiment P G) where
  delay : Ω → ℝ
  U : ℕ → Ω → ℝ
  V : ℝ
  mean : G.μ = ouMean
  nonneg : ∀ ω, 0 ≤ delay ω
  integrable : Integrable delay P
  times : ∀ ω i, A.t ω i = G.a + (delay ω + ∑ j ∈ range i, U j ω)
  meas : ∀ i, Measurable (U i)
  indep : iIndepFun U P
  square : ∀ i, MemLp (fun ω => U i ω - G.μ) 2 P
  centered : ∀ i, ∫ ω, U i ω - G.μ ∂P = 0
  variance : ∀ i, (∫ ω, (U i ω - G.μ)^2 ∂P) ≤ V
  regular : ∀ᵐ ω ∂P, Monotone (A.t ω) ∧ G.peaks (A.t ω) (fun i => A.M i ω) (A.X ω)
  tail : ∀ i < G.n, ∀ u : ℝ, 1 < u → P.real {ω | u < A.M i ω} = ouScale 1 / ouScale u

/-- Error event for the strong approximation, before centering by the barrier. -/
def couplingLoss (A : CycleExperiment P G) : Set Ω := {ω | ¬ ∀ s ∈ Icc G.a G.b,
    ∀ j, G.sample j → |exp s - j| ≤ 1 → |A.X ω s - A.Y ω j| ≤ G.η/2}

/-- A crossing before the first regeneration is charged separately. -/
def beforeStart (A : CycleExperiment P G) (u : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc G.a G.b, s ≤ A.t ω 0 ∧ u < A.X ω s}

structure PathBudget (A : CycleExperiment P G) where
  u : ℝ
  α : ℝ
  β : ℝ
  floor : ∀ s ∈ Icc G.a G.b, u ≤ G.f s - (G.κ + G.η)
  modulus : ∀ s ∈ Icc G.a G.b, ∀ j, G.sample j → |exp s - j| ≤ 1 →
    |G.f s - G.f (log j)| ≤ G.η/2
  coupling : P.real (couplingLoss A) ≤ α
  initial : P.real (beforeStart A u) ≤ β

def exceptionCost (R : Regeneration A) (H : PathBudget A) : ℝ :=
  ((∫ ω, R.delay ω ∂P) / G.d + G.n * R.V / G.d^2) + (H.α + H.β)

variable [IsProbabilityMeasure P]

theorem clock_charge (R : Regeneration A) :
    P.real A.clockError ≤ (∫ ω, R.delay ω ∂P) / G.d + G.n * R.V / G.d^2 := by
  refine le_trans (measureReal_mono ?_) (cycle_clock_bound P R.U R.delay G.μ R.V
    R.meas R.indep R.square R.centered R.variance R.nonneg R.integrable G.n
    (G.step.trans_le G.scale))
  intro ω h
  change ¬ ∀ i ≤ G.n, |A.t ω i - (G.a + i*G.μ)| ≤ 2*G.d at h
  push Not at h
  obtain ⟨i,hi,hu⟩ := h
  rw [R.times,add_sub_add_left_eq_sub] at hu
  exact ⟨i,hi,hu.le⟩

theorem path_charge (R : Regeneration A) (H : PathBudget A) :
    P.real A.pathError ≤ H.α + H.β := by
  have sub : A.pathError ≤ᵐ[P] couplingLoss A ∪ beforeStart A H.u := by
    filter_upwards [R.regular] with ω hr
    intro he
    by_contra hn
    obtain ⟨hn₁,hn₂⟩ := not_or.mp hn
    have hc := not_not.mp (show ¬ ¬ _ from hn₁)
    refine he ⟨?_, hr.2, ?_, ?_,hr.1⟩
    · intro s hs j hj h
      rw [abs_le]
      have h₁ := abs_le.mp (hc s hs j hj h)
      have h₂ := abs_le.mp (H.modulus s hs j hj h)
      constructor <;> linarith
    · intro s hs ht
      exact (le_of_not_gt fun h => hn₂ ⟨s,hs,ht,h⟩).trans (H.floor s hs)
    · rw [R.times]
      simpa using R.nonneg ω
  have hm : P.real A.pathError ≤ P.real (couplingLoss A ∪ beforeStart A H.u) :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae sub)
  exact hm.trans ((measureReal_union_le _ _).trans (add_le_add H.coupling H.initial))

theorem total_charge (R : Regeneration A) (H : PathBudget A) :
    P.real A.clockError + P.real A.pathError ≤ exceptionCost R H :=
  add_le_add (clock_charge R) (path_charge R H)

end Lacunary
