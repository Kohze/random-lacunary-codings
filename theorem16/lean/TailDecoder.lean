import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Lacunary

variable {Ω A R : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A Borel passing relation that singles out the sampled real number
almost surely admits a measurable decoder. Uniqueness is needed only
on the true joint law. We never project the relation to select a point. -/
theorem conditional_decoder (X : Ω → R) (Z : Ω → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (D : Set (R × ℝ)) (hD : MeasurableSet D)
    (h : ∀ᵐ ω ∂μ, ∀ z, (X ω, z) ∈ D ↔ z = Z ω) :
    ∃ f : R → ℝ, Measurable f ∧ ∀ᵐ ω ∂μ, f (X ω) = Z ω := by
  let K := condDistrib Z X μ
  have ht : ∀ᵐ p ∂(μ.map X ⊗ₘ K), p ∈ D := by
    unfold K
    rw [compProd_map_condDistrib hX.aemeasurable hZ.aemeasurable]
    apply (ae_map_iff (hX.prodMk hZ).aemeasurable hD).mpr
    filter_upwards [h] with ω hw using (hw (Z ω)).mpr rfl
  have hm : ∀ᵐ ω ∂μ, ∀ᵐ z ∂K (X ω), (X ω,z) ∈ D :=
    ae_of_ae_map hX.aemeasurable (Measure.ae_ae_of_ae_compProd ht)
  refine ⟨fun y => ∫ z, z ∂K y, (stronglyMeasurable_id.integral_kernel (κ := K)).measurable, ?_⟩
  filter_upwards [h,hm] with ω hw hm'
  have he : (fun z : ℝ => z) =ᵐ[K (X ω)] (fun _ => Z ω) := by
    filter_upwards [hm'] with z hz using (hw z).mp hz
  change (∫ z, z ∂K (X ω)) = _
  rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]

/-- Discard n letters without changing the indexing of later observations. -/
def maskPrefix (a : A) (n : ℕ) (y : ℕ → A) (i : ℕ) := if n ≤ i then y i else a

/-- Single Borel decoder invariant under changing any finite prefix.
The construction handles all deletions at once by a pointwise limsup. -/
theorem tail_decoder (Y : Ω → ℕ → A) (Z : Ω → ℝ) (a : A)
    (hY : Measurable Y) (hZ : Measurable Z)
    (D : Set ((ℕ → A) × ℝ)) (hD : MeasurableSet D)
    (hinv : ∀ y y' : ℕ → A, y =ᶠ[atTop] y' → ∀ z, (y,z) ∈ D ↔ (y',z) ∈ D)
    (h : ∀ᵐ ω ∂μ, ∀ z, (Y ω, z) ∈ D ↔ z = Z ω) :
    ∃ f : (ℕ → A) → ℝ, Measurable f ∧
      (∀ y y', y =ᶠ[atTop] y' → f y = f y') ∧ ∀ᵐ ω ∂μ, f (Y ω) = Z ω := by
  have hm (n : ℕ) : Measurable (maskPrefix a n) := by
    apply measurable_pi_iff.mpr
    intro i
    by_cases hi : n ≤ i
    · simpa only [maskPrefix,hi,↓reduceIte] using
        (measurable_pi_apply i : Measurable (fun y : ℕ → A => y i))
    · simp only [maskPrefix,hi,↓reduceIte]
      exact measurable_const
  have he (n : ℕ) : ∀ᵐ ω ∂μ, ∀ z, (maskPrefix a n (Y ω), z) ∈ D ↔ z = Z ω := by
    filter_upwards [h] with ω hw
    intro z
    apply Iff.trans _ (hw z)
    apply hinv
    filter_upwards [eventually_ge_atTop n] with i hi
    simp [maskPrefix, hi]
  choose f hf hgood using
    fun n => conditional_decoder μ _ Z ((hm n).comp hY) hZ D hD (he n)
  refine ⟨fun y => limsup (fun n => f n (maskPrefix a n y)) atTop,
    Measurable.limsup (fun n => (hf n).comp (hm n)),?_,?_⟩
  · intro y y' hyy
    obtain ⟨N,hN⟩ := eventually_atTop.mp hyy
    apply limsup_congr
    filter_upwards [eventually_ge_atTop N] with n hn
    apply congrArg (f n)
    funext i
    by_cases hi : n ≤ i
    · simp [maskPrefix, hi, hN i (hn.trans hi)]
    · simp [maskPrefix, hi]
  · filter_upwards [ae_all_iff.mpr hgood] with ω hω
    apply Tendsto.limsup_eq
    exact (tendsto_const_nhds (x := Z ω)).congr (fun n => (hω n).symm)

end Lacunary
