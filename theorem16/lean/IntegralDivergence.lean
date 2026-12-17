import RecoveryBranch
import Competitors
import GridOscillation
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

/-- At one fixed comparison parameter, conditions on the coding map
and the two finite tests. The record may differ outside the tested blocks.
The almost sure eventual conditions are uniform in the alternative z
in the order displayed, with the exceptional null set fixed before z. -/
structure RecordEstimates {Ξ A B : Type*} [MeasurableSpace Ξ] [MeasurableSpace A]
    [MeasurableSpace B] (law : Measure Ξ) (P : Measure (ℕ → A))
    (Y : Ξ → ℕ → A) (Z : Ξ → ℝ) (D : ℕ → Set Ξ) where
  H : HorizonScores A
  cap : ℕ → ℝ
  res : ℕ → ℕ → ℝ → ℝ → Prop
  F : ℕ → Set (ℕ → A)
  p : ℕ → Measure B
  prob : ∀ i, IsProbabilityMeasure (p i)
  U : Ξ → ℕ → B
  Φ : ℝ → (ℕ → B) → (ℕ → A)
  ymeas : Measurable Y
  zmeas : Measurable Z
  trueMean : ∀ᵐ ω ∂law, accurateMeans H (Y ω) (Z ω)
  transfer : ∀ᵐ ω ∂law, ∀ᶠ i in atTop, ω ∈ D i → (Y ω,Z ω) ∈ (horizonTests H).late i
  draw : ∀ᶠ i in atTop, ∀ N ∈ H.good i, cap N ≤ H.threshold N
  upper : ∀ᵐ ω ∂law, ∀ᶠ i in atTop, ∀ N ∈ H.good i, ∀ z ∈ H.domain,
      ¬ res i N (Z ω) z → H.total i N (Y ω,z) ≤ cap N
  gap : ∀ m : ℕ, ∀ᵐ ω ∂law, ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop,
      ∀ N ∈ H.good i, ∀ z ∈ H.domain, 1 / (m + 1 : ℝ) ≤ |z - Z ω| →
        res i N (Z ω) z → H.mean i N (Y ω,z) ≤ H.mean i N (Y ω,Z ω) - η
  events : ∀ i, MeasurableSet (F i)
  cover : ∀ i y z, (y,z) ∈ (horizonTests H).late i → y ∈ F i
  cost : Summable (fun i => P.real (F i))
  umeas : Measurable U
  dom : law.map (fun ω => (Z ω, U ω)) ≪ (law.map Z).prod (Measure.infinitePi p)
  code : Measurable (Function.uncurry Φ)
  finite : ∀ᵐ z ∂law.map Z, ∀ u v : ℕ → B, u =ᶠ[atTop] v → Φ z u =ᶠ[atTop] Φ z v
  agrees : ∀ᵐ ω ∂law, Y ω =ᶠ[atTop] Φ (Z ω) (U ω)

/-- Conditional reduction of the divergent integral test. Neither
independence of windows in an epoch nor independence under a fixed
parameter is required. The window and coding estimates are inputs. -/
theorem integral_divergence_branch
    {Ω C Ξ ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Ξ]
    [mβ : MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {w : ℝ → ℝ} {a : ℝ}
    (G : PrecisionGrid (logWindow w) a) (hw : Continuous w)
    (W : RecoveryWindows μ G)
    (X : ι → Ω → β) (hX : ∀ t, Measurable (X t)) (hi : iIndepFun X μ)
    (block : ℕ → Set ι)
    (hg : ∀ i, MeasurableSet[⨆ t ∈ block i, mβ.comap (X t)] (epoch G.m W.E i))
    (hd : ∀ r : Fin 16, Pairwise (fun i j : ℕ =>
      Disjoint (block (i * 16 + r.val)) (block (j * 16 + r.val))))
    (ν : Measure C) [IsProbabilityMeasure ν] (K : Kernel C Ξ) [IsMarkovKernel K]
    (f : Ω → C × Ξ) (hf : Measurable f) (hdom : ν ⊗ₘ K ≪ μ.map f)
    (D : ℕ → Set (C × Ξ)) (hm : ∀ i, MeasurableSet (D i))
    (hc : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, (∃ j < G.m i, ω ∈ W.E i j) → f ω ∈ D i)
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (a₀ : A) (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    (Y : C → Ξ → ℕ → A) (Z : C → Ξ → ℝ)
    (hest : ∀ᵐ c ∂ν, Nonempty (RecordEstimates (B := B) (K c) P (Y c) (Z c)
      (fun i => {x | (c,x) ∈ D i})))
    (h : ¬ IntegrableOn (rate (logWindow w)) (Ioi a)) :
    ∀ᵐ c ∂ν, (K c).map (Y c) ⟂ₘ P ∧ TailIdentifies (K c) (Y c) (Z c) := by
  have hb : Continuous (logWindow w) :=
    continuous_iff_continuousAt.mpr fun x => (logWindow_derivative hw x).continuousAt
  have hl := late_crossings_at_parameters μ G hb.continuousOn W X hX hi block hg hd
    ν K f hf hdom D hm hc h
  filter_upwards [hl,hest] with c ho he
  obtain ⟨e⟩ := he
  let := e.prob
  exact fixed_bin_recovery (K c) P (Y c) (Z c) a₀ e.ymeas e.zmeas (horizonTests e.H)
    (e.trueMean.mono fun _ ht => horizon_early e.H ht)
    (fun i => {x | (c,x) ∈ D i}) ho e.transfer
    (horizon_separated e.H (K c) (Y c) (Z c) e.res e.cap e.draw e.trueMean e.upper e.gap) e.F e.events e.cover e.cost
    e.p e.U e.umeas e.dom e.Φ e.code e.finite e.agrees

end Lacunary
