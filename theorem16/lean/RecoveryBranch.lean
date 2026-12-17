import PrecisionWindows
import CandidateTests
import TailZero
import IncrementBlocks
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

/-- Move a full-probability sequence of late successes from the coupled
iid experiment to typical comparison environments. Independence is used
only under μ. Parameter c may include the comparison scales. The kernel
K may use a nonuniform point law dominated by the uniform law. -/
theorem late_crossings_at_parameters
    {Ω C Ξ ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace C] [MeasurableSpace Ξ]
    [mβ : MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {B : ℝ → ℝ} {a : ℝ}
    (G : PrecisionGrid B a) (hB : ContinuousOn B (Ici a))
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
    (h : ¬ IntegrableOn (rate B) (Ioi a)) :
    ∀ᵐ c ∂ν, ∀ᵐ x ∂K c, ∃ᶠ i in atTop, (c,x) ∈ D i := by
  have he := independent_residue_epochs μ G.m W.E X hX hi block hg hd
  have hw := precision_divergence μ G hB W he h
  have ht : ∀ᵐ x ∂μ.map f, x ∈ limsup D atTop := by
    apply (ae_map_iff hf.aemeasurable (MeasurableSet.measurableSet_limsup hm)).mpr
    filter_upwards [hw,hc] with ω ho hp
    exact mem_limsup_iff_frequently_mem.mpr
      ((ho.and_eventually hp).mono fun _ hv => hv.2 hv.1)
  have hk := Measure.ae_ae_of_ae_compProd (hdom.ae_le ht)
  simpa only [mem_limsup_iff_frequently_mem] using hk

/-- Tail equivalence modulo null sets expressed using a single decoder
in one direction and the pullback of each tail event in the other. -/
def TailIdentifies {Ω A : Type*} [MeasurableSpace Ω] [mA : MeasurableSpace A]
    (μ : Measure Ω) (Y : Ω → ℕ → A) (Z : Ω → ℝ) : Prop :=
  (∃ f : (ℕ → A) → ℝ, Measurable f ∧
    (∀ y y', y =ᶠ[atTop] y' → f y = f y') ∧ ∀ᵐ ω ∂μ, f (Y ω) = Z ω) ∧
  ∀ s : Set (ℕ → A), MeasurableSet[limsup (fun i : ℕ =>
    MeasurableSpace.comap (fun y : ℕ → A => y i) mA) atTop] s →
    ∃ t : Set ℝ, MeasurableSet t ∧ ∀ᵐ ω ∂μ, Y ω ∈ s ↔ Z ω ∈ t

/-- Fixed-bin conclusion. Success transfers only on tested blocks.
The actual and comparison records need not be eventually equal.
The upper tail inclusion uses a separate representation by independent
coordinates under a dominating law. -/
theorem fixed_bin_recovery
    {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Measure (ℕ → A)) [IsProbabilityMeasure P]
    (Y : Ω → ℕ → A) (Z : Ω → ℝ) (a : A) (hY : Measurable Y) (hZ : Measurable Z)
    (T : CandidateTests A)
    (he : ∀ᵐ ω ∂μ, ∀ n, ∀ᶠ i in atTop, (Y ω,Z ω) ∈ T.early n i)
    (D : ℕ → Set Ω) (hl : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, ω ∈ D i)
    (hmatch : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∈ D i → (Y ω,Z ω) ∈ T.late i)
    (hx : ∀ᵐ ω ∂μ, ∀ z, z ≠ Z ω → ∃ n, ∀ᶠ i in atTop,
      (Y ω,z) ∈ T.late i → (Y ω,z) ∉ T.early n i)
    (F : ℕ → Set (ℕ → A)) (hm : ∀ i, MeasurableSet (F i))
    (hf : ∀ i y z, (y,z) ∈ T.late i → y ∈ F i)
    (hs : Summable (fun i => P.real (F i)))
    (p : ℕ → Measure B) [∀ i, IsProbabilityMeasure (p i)]
    (U : Ω → ℕ → B) (hU : Measurable U)
    (hac : μ.map (fun ω => (Z ω, U ω)) ≪ (μ.map Z).prod (Measure.infinitePi p))
    (Φ : ℝ → (ℕ → B) → (ℕ → A)) (hΦ : Measurable (Function.uncurry Φ))
    (hfinite : ∀ᵐ z ∂μ.map Z, ∀ u v : ℕ → B, u =ᶠ[atTop] v → Φ z u =ᶠ[atTop] Φ z v)
    (hcode : ∀ᵐ ω ∂μ, Y ω =ᶠ[atTop] Φ (Z ω) (U ω)) :
    μ.map Y ⟂ₘ P ∧ TailIdentifies μ Y Z := by
  have ht : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, (Y ω,Z ω) ∈ T.late i := by
    filter_upwards [hl,hmatch] with ω ho hp
    exact (ho.and_eventually hp).mono fun _ hv => hv.2 hv.1
  refine ⟨singular_candidate_record T μ P Y Z hY ht F hm hf hs,
    recovery_from_two_tests T μ Y Z a hY hZ he ht hx, ?_⟩
  intro s h
  obtain ⟨hs',hinv⟩ := mem_tail_iff_invariant.mp h
  exact tail_of_eventual_code p hZ hU hac hΦ hfinite hcode hs' hinv

end Lacunary
