import ConditionalComparison

open Filter Real Finset MeasureTheory ProbabilityTheory
noncomputable section
namespace Irregular

variable {Ω B Y κ : Type*} [MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace Y]
    [Countable Y] [MeasurableSingletonClass Y]

/-- Disintegrate the observable event only, after the true-path argument.
    Neither the coupling nor its increment laws need persist under conditioning. -/
theorem conditional_grid_test {μ : Measure Ω}
    (ν : Measure B) [IsProbabilityMeasure ν] (Q : Kernel B (ℕ → Y)) [IsMarkovKernel Q]
    (Z : Ω → B × (ℕ → Y)) (hz : Measurable Z) (hlaw : μ.map Z = ν ⊗ₘ Q)
    {p : ℕ → Measure Y} [∀ i, IsProbabilityMeasure (p i)]
    {G : B → EpochGrid κ} (R : ∀ b, LetterGrid (G b) p)
    (he : ∀ n, MeasurableSet {z : B × (ℕ → Y) | wins (R z.1) n z.2})
    (m : ℕ) (hd : ∀ᵐ b ∂ν, ∀ᶠ n in atTop, ∀ j ∈ candidates (G b) n,
      ∀ t ∈ (R b).dates n j, m ≤ t)
    (hw : ∀ᵐ ω ∂μ, ∃ᶠ n in atTop, wins (R (Z ω).1) n (Z ω).2) :
    ∀ᵐ b ∂ν, (Measure.infinitePi p).map (dropLetters m) ⟂ₘ (Q b).map (dropLetters m) := by
  let U := fun n => {z : B × (ℕ → Y) | wins (R z.1) n z.2}
  have h : ∀ᵐ z ∂(ν ⊗ₘ Q), z ∈ limsup U atTop := by
    rw [← hlaw, ae_iff]
    change μ.map Z (limsup U atTop)ᶜ = 0
    rw [Measure.map_apply hz (MeasurableSet.measurableSet_limsup he).compl]
    change μ {ω | Z ω ∉ limsup U atTop} = 0
    rw [← ae_iff]
    exact hw.mono fun _ h' => mem_limsup_iff_frequently_mem.mpr h'
  filter_upwards [hd,Measure.ae_ae_of_ae_compProd h] with b hb hh
  have hr := letter_grid_separation (R b) (Q b) id measurable_id m hb
    (hh.mono fun _ h' => mem_limsup_iff_frequently_mem.mp h')
  rwa [Measure.map_id] at hr

end Irregular
