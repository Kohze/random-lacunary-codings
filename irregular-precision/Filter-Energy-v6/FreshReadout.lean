import FreshLetter
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {Ω κ A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

/-- The finite readout must cover the law up to a null set. -/
theorem finite_readout (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset κ) (g : Ω → κ)
    (hg : ∀ᵐ x ∂μ, g x ∈ S) (hs : ∀ i ∈ S, MeasurableSet {x | g x = i})
    (F : κ → ℝ) :
    (∫ x, F (g x) ∂μ) = ∑ i ∈ S, μ.real {x | g x = i} * F i := by
  let H := fun i => ({x | g x = i} : Set Ω).indicator (fun _ => F i)
  have hi : ∀ i ∈ S, Integrable (H i) μ := fun i h => (integrable_const _).indicator (hs i h)
  have he : (fun x => F (g x)) =ᵐ[μ] fun x => ∑ i ∈ S, H i x := by
    filter_upwards [hg] with x hx
    rw [sum_eq_single_of_mem (g x) hx]
    · exact (Set.indicator_of_mem (show x ∈ {z | g z = g x} from rfl) (fun _ => F (g x))).symm
    intro i _ hn
    exact Set.indicator_of_notMem (show x ∉ {z | g z = i} from Ne.symm hn) _
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  apply sum_congr rfl
  intro i h
  unfold H
  rw [integral_indicator (hs i h),setIntegral_const,smul_eq_mul]

def logBin (ψ : ℝ → ℝ) (D : κ → Set ℝ) (i : κ) :=
  binDensity volume (logDensity ψ) (exp ⁻¹' D i)

theorem fresh_readout (m d : Measure ℝ) [IsProbabilityMeasure d] (q : Measure A)
    [IsProbabilityMeasure q] (S : Finset A) [MeasurableSingletonClass A]
    (hs : ∀ᵐ y ∂q, y ∈ S) (T : Finset κ) (D : κ → Set ℝ) (g : ℝ → κ)
    (hg : ∀ᵐ y ∂d, g y ∈ T) (ht : ∀ i ∈ T, MeasurableSet {x | g x = i})
    (a b : ℝ) (ρ ψ : ℝ → ℝ)
    (hd : ∀ i ∈ T, d.real {x | g x = i} = ∫ y in D i, ψ y)
    (hr : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (hm : m = (volume.restrict (Set.Ioc a b)).withDensity (fun x => ENNReal.ofReal (ρ x)))
    (W : A → ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    (∫ c, ∫ y, ∫ x, ∫ z,
      (spreadChange (logBin ψ D (g y)) f (fun u => W c (exp (v+u)*x)) z)^2
      ∂volume ∂m ∂d ∂q) =
    ∑ c ∈ S, q.real {c} * freshSquare a b ρ ψ T D (W c) f v := by
  let H := fun c i x z => (spreadChange (logBin ψ D i) f (fun u => W c (exp (v+u)*x)) z)^2
  refine (finite_readout q S id hs (fun i _ => measurableSet_singleton i)
    (fun c => ∫ y, ∫ x, ∫ z, H c (g y) x z ∂volume ∂m ∂d)).trans ?_
  apply sum_congr rfl
  intro c _
  apply congrArg (q.real {c} * ·)
  refine (finite_readout d T g hg ht (fun i => ∫ x, ∫ z, H c i x z ∂volume ∂m)).trans ?_
  unfold freshSquare
  apply sum_congr rfl
  intro i hi
  rw [hd i hi,hm,integral_withDensity_eq_integral_toReal_smul hr.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply congrArg ((∫ y in D i, ψ y) * ·)
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hn x),smul_eq_mul,integral_const_mul]
  rfl

end Irregular
