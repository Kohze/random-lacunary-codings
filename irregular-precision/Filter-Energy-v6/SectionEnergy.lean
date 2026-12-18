import TotalProfile
import PairRefresh
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {A κ : Type*} [MeasurableSpace A]
    {p : ℕ → Measure ℝ} [∀ i, IsProbabilityMeasure (p i)]
    {q : ℕ → Measure A} [∀ i, IsProbabilityMeasure (q i)]


abbrev recordLaw (p : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (p i)]
    (q : ℕ → Measure A) [∀ i, IsProbabilityMeasure (q i)] :=
  (Measure.infinitePi p).prod (Measure.infinitePi q)

namespace FilterChain
variable (d : FilterChain p q κ)

def sectionCost (i t : ℕ) (w : Scales × Letters A) :=
  ∫ u, (exp (-((d.block i).V w.1 t)/2) * d.rawTotal i t w.1 w.2 u)^2

theorem section_energy (i t : ℕ)
    (hi : Integrable (fun z => d.weightedTotal i t z ^ 2) (jointLaw p q)) :
    (∀ᵐ w ∂recordLaw p q, Integrable (fun u => d.rawTotal i t w.1 w.2 u ^ 2)) ∧
    Integrable (d.sectionCost i t) (recordLaw p q) ∧
    (∫ w, d.sectionCost i t w ∂recordLaw p q) =
      ∫ z, d.weightedTotal i t z ^ 2 ∂jointLaw p q := by
  let h := swap_second (Measure.infinitePi p) (Measure.infinitePi q) (volume : Measure ℝ)
  let H := fun z : (Scales × Letters A) × ℝ => d.weightedTotal i t ((z.1.1,z.2),z.1.2) ^ 2
  have hh : Integrable H ((recordLaw p q).prod volume) := h.integrable_comp_of_integrable hi
  have he : (∫ z, d.weightedTotal i t z ^ 2 ∂jointLaw p q) =
      ∫ z, H z ∂(recordLaw p q).prod volume :=
    (congrArg (fun ν => ∫ z, d.weightedTotal i t z ^ 2 ∂ν) h.map_eq.symm).trans
      (integral_map h.measurable.aemeasurable (by rw [h.map_eq]; exact hi.1))
  have hc : (fun w => ∫ u, H (w,u)) = d.sectionCost i t := by
    funext w
    simp only [H,sectionCost,d.weighted_eq]
  rw [he,integral_prod _ hh,← hc]
  refine ⟨?_,hh.integral_prod_left,rfl⟩
  filter_upwards [hh.prod_right_ae] with w hw
  have h' := hw.const_mul ((exp (-((d.block i).V w.1 t)/2))^2)⁻¹
  simpa only [H,d.weighted_eq,mul_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero 2 (exp_pos _).ne'),one_mul] using h'

end FilterChain
end Irregular
