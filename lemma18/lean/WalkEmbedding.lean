import InitialLeg
import DyadicTail
import BarrierModulus
import WindowSchedule

open MeasureTheory ProbabilityTheory Set Real Finset
noncomputable section
namespace Lacunary

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : CycleWindow} {A : CycleExperiment P G} {w : ℝ → ℝ}

/-- The unnormalized walk W has unit variance per step in the intended
application. Its embedding durations are distinct from the OU cycle
lengths. The block exceptions must cover real times, not just integers. -/
structure WalkEmbedding (A : CycleExperiment P G) where
  B : Ω → ℝ → ℝ
  W : ℕ → Ω → ℝ
  U : ℕ → Ω → ℝ
  E : ℕ → Set Ω
  V : ℝ
  C : ℝ
  n : ℕ
  hn : 2 ≤ n
  first : (n:ℝ) ≤ exp G.a
  tolerance : 4*(n:ℝ)^(-(0.14:ℝ)) ≤ G.η/2
  walk : ∀ ω j, G.sample j → A.Y ω j = W j ω / √(j:ℝ)
  lamperti : ∀ ω s, s ∈ Icc G.a G.b → A.X ω s = B ω (exp s) / √(exp s)
  meas : ∀ i, Measurable (U i)
  indep : iIndepFun U P
  square : ∀ i, MemLp (fun ω => U i ω - 1) 2 P
  mean : ∀ i, ∫ ω, U i ω - 1 ∂P = 0
  hv : 0 ≤ V
  variance : ∀ i, (∫ ω, (U i ω - 1)^2 ∂P) ≤ V
  embed : ∀ᵐ ω ∂P, ∀ j, W j ω = B ω (∑ i ∈ range j, U i ω)
  hc : 0 ≤ C
  exception : ∀ k ≥ n, P.real (E k) ≤ C * (k:ℝ)^(-(0.2:ℝ))
  osc : ∀ k ≥ n, ∀ ω ∉ E k, ∀ j : ℕ, k ≤ j → j ≤ 2*k → ∀ t : ℝ,
    |t-j| ≤ (k:ℝ)^(0.6:ℝ)+1 → |B ω t - B ω j| ≤ (k:ℝ)^(0.36:ℝ)
  amplitude : ∀ k ≥ n, ∀ ω ∉ E k, ∀ j : ℕ, k ≤ j → j ≤ 2*k → |B ω j| ≤ (k:ℝ)^(0.6:ℝ)

def WalkEmbedding.cost (J : WalkEmbedding A) :=
  (2*J.V+J.C) * (J.n:ℝ)^(-(0.2:ℝ)) * (1 - (2:ℝ)^(-(0.2:ℝ)))⁻¹

theorem walk_coupling_charge [IsProbabilityMeasure P] (J : WalkEmbedding A) :
    P.real (couplingLoss A) ≤ J.cost := by
  refine le_trans (measureReal_mono ?_) (embedded_walk_tail P J.W J.B J.U J.meas J.indep
    J.square J.mean J.hv J.variance J.embed J.hn J.E J.hc J.exception J.osc J.amplitude)
  intro ω h
  simp only [couplingLoss,mem_ofPred_eq] at h
  push Not at h
  obtain ⟨s,hs,j,hj,h,hu⟩ := h
  have hn : (J.n:ℝ) ≤ j := J.first.trans hj.1
  refine ⟨j,by exact_mod_cast hn,exp s,h,?_⟩
  rw [J.walk ω j hj,J.lamperti ω s hs,abs_sub_comm] at hu
  exact J.tolerance.trans_lt hu

/-- Inputs for the stationary initial excursion, up to return to zero. -/
structure InitialExcursion (A : CycleExperiment P G) where
  u : ℝ
  hu : 4 ≤ u
  floor : ∀ s ∈ Icc G.a G.b, u ≤ G.f s - (G.κ + G.η)
  gaussian : P.real {ω | u/2 ≤ A.X ω G.a} ≤ exp (-(u^2/8))
  exit : P.real (beforeStart A u ∩ {ω | A.X ω G.a < u/2}) ≤ ouScale (u/2) / ouScale u

def WindowSchedule.segment (S : WindowSchedule G w) :
    BarrierSegment w G.a (G.b+4*G.d) where
  w' := S.w'
  D := S.D
  ha := S.ha
  high := by nlinarith [S.high,S.hC]
  correction := S.correction
  hD := S.hD
  growth := S.growth
  deriv := fun s hs => S.deriv s ⟨hs.1,by linarith [hs.2,G.scale,G.step]⟩

def embeddedBudget [IsProbabilityMeasure P] (S : WindowSchedule G w)
    (J : WalkEmbedding A) (I : InitialExcursion A) (hf : G.f = ouBarrier w)
    (hη : S.segment.slope ≤ G.η/2) : PathBudget A where
  u := I.u
  α := J.cost
  β := 9 * exp (-(I.u^2/8))
  floor := I.floor
  modulus := S.segment.sample_modulus (by linarith [G.step,G.scale]) hf hη
  coupling := walk_coupling_charge J
  initial := initial_leg_bound A I.hu I.gaussian I.exit

end Lacunary
