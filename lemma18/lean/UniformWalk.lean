import WalkEmbedding
import MovingBoundary

open MeasureTheory ProbabilityTheory Set Real Finset Filter
noncomputable section
namespace Lacunary

/-- A single test window, independent of the perturbation sequence.
The three probability inputs are recorded on a common probability space. -/
structure WalkTest {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (w : ℝ → ℝ) where
  G : CycleWindow
  A : CycleExperiment P G
  S : WindowSchedule G w
  R : Regeneration A
  J : WalkEmbedding A
  I : InitialExcursion A
  barrier : G.f = ouBarrier w
  slope : S.segment.slope ≤ G.η/2

namespace WalkTest
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {w : ℝ → ℝ}
  (T : WalkTest P w)

def Q := movingHazard T.G w

def event (e : ℕ → ℝ) : Set Ω := {ω | ∀ j : ℕ,
    exp T.G.a ≤ j → (j:ℝ) ≤ exp T.G.b →
    T.J.W j ω / √(j:ℝ) ≤ ouBarrier w (log j) + e j}

theorem event_eq (e : ℕ → ℝ) : T.event e = T.A.walkEvent e := by
  ext ω
  constructor
  · intro h j hj
    rw [T.J.walk ω j hj,T.barrier]
    exact h j hj.1 hj.2
  · intro h j hl hu
    have hh := h j ⟨hl,hu⟩
    rwa [T.J.walk ω j ⟨hl,hu⟩,T.barrier] at hh

theorem event_measurable (e : ℕ → ℝ) : MeasurableSet (T.event e) :=
  T.event_eq e ▸ T.A.walkEvent_measurable e

def loss :=
  ((∫ ω, T.R.delay ω ∂P) / T.G.d + T.G.n * T.R.V / T.G.d^2) +
  (T.J.cost + 9 * exp (-(T.I.u^2/8)))

def quadratic := T.S.bound * (T.Q + T.S.error)

theorem comparison [IsProbabilityMeasure P] (hs : T.S.bound ≤ 1/2)
    (e : ℕ → ℝ) (he : ∀ j, T.G.sample j → |e j| ≤ T.G.κ) :
    exp (-T.S.error - 2*T.quadratic) - T.loss * exp T.Q ≤
      P.real (T.event e) * exp T.Q ∧
    P.real (T.event e) * exp T.Q ≤ exp T.S.error + T.loss * exp T.Q := by
  rw [T.event_eq]
  exact moving_boundary_bounds T.S T.R
    (embeddedBudget T.S T.J T.I T.barrier T.slope) T.barrier hs e he

end WalkTest

/-- Uniform relative error for every admissible perturbation. The index
filter may simultaneously vary endpoints and the horizon. The four
smallness conditions involve explicit scalar quantities only. -/
theorem conditional_moving_boundary {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w : ℝ → ℝ} {ι : Type*} {l : Filter ι}
    (T : ι → WalkTest P w)
    (hs : ∀ᶠ i in l, (T i).S.bound ≤ 1/2)
    (hE : Tendsto (fun i => (T i).S.error) l (nhds 0))
    (hB : Tendsto (fun i => (T i).quadratic) l (nhds 0))
    (hX : Tendsto (fun i => (T i).loss * exp (T i).Q) l (nhds 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ e : ℕ → ℝ,
      (∀ j, (T i).G.sample j → |e j| ≤ (T i).G.κ) →
      |P.real ((T i).event e) / exp (-(T i).Q) - 1| < δ := by
  intro δ hδ
  have hl := (hE.neg.sub (hB.const_mul 2)).rexp.sub hX
  have hu := hE.rexp.add hX
  simp only [neg_zero, mul_zero, sub_zero, add_zero, exp_zero] at hl hu
  filter_upwards [hs,hl.eventually (Ioi_mem_nhds (show 1-δ < (1:ℝ) by linarith)),
    hu.eventually (Iio_mem_nhds (show (1:ℝ) < 1+δ by linarith))] with i hi hlo hhi
  intro e he
  rw [exp_neg,div_inv_eq_mul,abs_lt]
  obtain ⟨h₁,h₂⟩ := (T i).comparison hi e he
  change (1:ℝ)-δ < exp (-(T i).S.error - 2*(T i).quadratic) - (T i).loss * exp (T i).Q at hlo
  change exp (T i).S.error + (T i).loss * exp (T i).Q < 1+δ at hhi
  constructor <;> linarith only [hlo,hhi,h₁,h₂]

end Lacunary
