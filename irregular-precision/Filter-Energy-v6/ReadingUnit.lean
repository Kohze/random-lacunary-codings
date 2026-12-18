import ResetIdentity
import ChainTail
open MeasureTheory Real
noncomputable section
namespace Irregular
variable {κ : Type*} {m : Measure ℝ} [IsProbabilityMeasure m]

theorem reading_nonnull (d : Reading m κ) :
    ∀ᵐ x ∂m, m.real {v | d.g v = d.g x} ≠ 0 := by
  have h : ∀ i ∈ d.T, ∀ᵐ x ∂m, d.g x = i → m.real {v | d.g v = i} ≠ 0 := by
    intro i _
    by_cases hi : m.real {v | d.g v = i} = 0
    · have hz : m {v | d.g v = i} = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hi
      have he : ∀ᵐ x ∂m, d.g x ≠ i := by rw [ae_iff]; simpa using hz
      exact he.mono fun _ hx h => (hx h).elim
    exact ae_of_all _ fun _ _ => hi
  filter_upwards [(Finset.eventually_all d.T).mpr h] with x hx
  exact hx _ (d.hg x) rfl

theorem reading_unit (d : Reading m κ) {a b : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ}
    (hp : Measurable ψ) (hn : ∀ x, 0 ≤ ψ x)
    (hs : ∀ x, x ∉ Set.Icc a b → ψ x = 0)
    (hm : m = volume.withDensity (fun x => ENNReal.ofReal (ψ x)))
    {x : ℝ} (hx : m.real {v | d.g v = d.g x} ≠ 0) :
    (∫ u, logBin ψ (fun i => {v | d.g v = i}) (d.g x) u) = 1 := by
  have he := d.ht _ (d.hg x)
  have hq : m.real {v | d.g v = d.g x} = ∫ v in {v | d.g v = d.g x}, ψ v := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using
      report_integral hp hn hm he (fun _ => 1)
  unfold logBin binDensity
  rw [integral_div,integral_indicator (he.preimage Real.measurable_exp),
    log_bin_mass ha hs he,← hq,div_self hx]

theorem spread_mass {K f : ℝ → ℝ} (hk : Measurable K) (hi : Integrable K)
    (hm : (∫ u, K u) = 1) (hf : Measurable f) (hj : Integrable f) :
    Integrable (spread K f) ∧ (∫ z, spread K f z) = ∫ z, f z := by
  let J := fun z : ℝ × ℝ => K (z.2-z.1) * f z.1
  have hme : Measurable J := (hk.comp (measurable_snd.sub measurable_fst)).mul
    (hf.comp measurable_fst)
  have hji : Integrable J (volume.prod volume) := by
    apply (integrable_prod_iff hme.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with u
      simp only [J,sub_eq_add_neg]
      exact ((measurePreserving_add_right volume (-u)).integrable_comp_of_integrable hi).mul_const _
    have he (u : ℝ) : (∫ z, ‖J (u,z)‖) = (∫ z, ‖K z‖) * ‖f u‖ := by
      simp only [J,norm_mul,integral_mul_const]
      rw [integral_sub_right_eq_self (fun z => ‖K z‖) u]
    simp_rw [he]
    exact hj.norm.const_mul _
  refine ⟨hji.integral_prod_right,?_⟩
  have he := spread_test hk hi hf hj (H:=fun _ => 1) measurable_const (B:=1) (by simp)
  simpa only [mul_one,integral_const_mul,hm] using he

theorem centered_mass {f L : ℝ → ℝ} (hi : Integrable f) (hl : Measurable L)
    {B : ℝ} (hb : ∀ v, |L v - 1| ≤ B) :
    (∫ z, f z * (L z - 1)) = (∫ z, f z * L z) - ∫ z, f z := by
  have h : Integrable (fun z => f z * L z) := by
    refine (hi.norm.mul_const (B+1)).mono' (hi.1.mul hl.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using (norm_add_le (L z - 1) 1).trans (add_le_add (hb z) le_rfl)
  simp_rw [mul_sub,mul_one]
  exact integral_sub h hi

end Irregular
