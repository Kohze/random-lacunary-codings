import PathFilter

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology ENNReal
noncomputable section
namespace Irregular

variable {Ω A B D : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace D] [Countable A] [MeasurableSingletonClass A]

/-- The filter may use enlarged reports. The final conditional law is
    taken on the specified measurable projection of those reports. -/
theorem project_joint_ac (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (T : Measure (B × (ℕ → A))) (ha : T ≪ ν.prod (Measure.infinitePi p))
    (f : B → D) (hf : Measurable f)
    (Q : Kernel D (ℕ → A)) [IsMarkovKernel Q]
    (he : T.map (Prod.map f id) = ν.map f ⊗ₘ Q) :
    ∀ᵐ b ∂ν.map f, conditionalConclusion p (Q b) := by
  have hm := hf.prodMap (measurable_id (α:=ℕ → A))
  have hx : ν.map f ⊗ₘ Q ≪ (ν.map f).prod (Measure.infinitePi p) := by
    have h := Measure.map_prod_map ν (Measure.infinitePi p) hf (measurable_id (α:=ℕ → A))
    rw [Measure.map_id] at h
    rw [← he,h]
    apply Measure.AbsolutelyContinuous.mk
    intro E hE
    rw [Measure.map_apply hm hE,Measure.map_apply hm hE]
    exact fun hz => ha hz
  let _ : IsProbabilityMeasure (ν.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  filter_upwards [conditional_tail _ p Q hx] with b hb
  exact ⟨hb.1,hb.2,ac_suffix_variation p (Q b) hb.1⟩

def stepCost (C startup : ℝ) (k j : ℕ) :=
  (if j = 0 then startup else 0) + innovationCost C (k+j)

theorem projected_path_filter {μ : Measure Ω} [IsProbabilityMeasure μ]
    (q : Resets) (F V : Ω → ℕ → ℝ) (hf : ∀ t, Measurable fun ω => F ω t)
    (hv : ∀ t, Measurable fun ω => V ω t)
    (hs : ∀ᵐ ω ∂μ, safePrefixes q (F ω) (V ω))
    (ν : Measure B) [IsProbabilityMeasure ν]
    (p : ℕ → Measure A) [∀ i, IsProbabilityMeasure (p i)]
    (Z : Ω → B × (ℕ → A)) (hz : Measurable Z)
    (hq : ∀ᵐ z ∂μ.map Z, z.2 ∈ legal p)
    (f : B → D) (hproj : Measurable f)
    (Q : Kernel D (ℕ → A)) [IsMarkovKernel Q]
    (he : (μ.map Z).map (Prod.map f id) = ν.map f ⊗ₘ Q)
    {C : ℝ} (hc : 0 ≤ C) (first : ℕ → ℝ)
    (h₀ : ∀ m, 0 ≤ first m) (h₁ : Tendsto first atTop (𝓝 0))
    (hfilter : ∀ᶠ m in atTop, pathFilter μ q F V m
      ((ν.prod (Measure.infinitePi p)).map (sideDrop (q.s m))) (sideDrop (q.s m) ∘ Z)
      (stepCost C (first m) (q.s m))) :
    ∀ᵐ b ∂ν.map f, conditionalConclusion p (Q b) := by
  let δ := fun m => μ.real (discarded q F V m) + (first m +
    ∑' i : ℕ, innovationCost C (q.s m+i))
  have hd : Tendsto δ atTop (𝓝 0) := by
    have h := (discard_tail μ q F V hf hv hs).add (h₁.add
      ((innovation_tail hc).comp q.mono.tendsto_atTop))
    simpa only [zero_add,Function.comp_def,δ] using h
  have ht : Tendsto (fun m => ENNReal.ofReal (δ m)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hd
  let _ : IsProbabilityMeasure (μ.map Z) := ⟨by rw [Measure.map_apply hz MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine project_joint_ac ν p _ (joint_suffix_ac ν p _ hq q.s _ ht ?_) f hproj Q he
  filter_upwards [hfilter] with m hm E hE
  have hw := measurable_sideDrop (A:=A) (B:=B) (q.s m)
  let _ : IsProbabilityMeasure ((ν.prod (Measure.infinitePi p)).map (sideDrop (q.s m))) :=
    ⟨by rw [Measure.map_apply hw MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  rw [Measure.map_map hw hz]
  refine path_filter_ineq (hw.comp hz) ?_ hm E hE
  intro n
  unfold stepCost
  rw [sum_add_distrib,sum_ite_eq']
  exact add_le_add (by split <;> first | exact le_rfl | exact h₀ m) (innovation_partial hc _ n)

end Irregular
