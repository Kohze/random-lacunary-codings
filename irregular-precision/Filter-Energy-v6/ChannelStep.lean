import StepFourier
open MeasureTheory Real Finset
noncomputable section
namespace Irregular

variable {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (c : ι → ℂ)

def intervalWave (x : ℝ) :=
  ∑ i ∈ S, (Set.Ico (a i) (b i)).indicator (fun _ => c i) (Int.fract x)

theorem intervalWave_periodic : Function.Periodic (intervalWave S a b c) 1 := by
  intro x
  simp only [intervalWave,Int.fract_add_one]

theorem intervalWave_eq : intervalWave S a b c =ᵐ[volume.restrict (Set.Ioc 0 1)]
    fun x => ∑ i ∈ S, (Set.Ioc (a i) (b i)).indicator (fun _ => c i) x := by
  have he : ∀ᵐ x ∂volume, ∀ i ∈ S,
      (x ∈ Set.Ico (a i) (b i) ↔ x ∈ Set.Ioc (a i) (b i)) := by
    exact (ae_ball_iff S.countable_toSet).mpr fun i _ =>
      (Ico_ae_eq_Ioc (μ:=volume) (a:=a i) (b:=b i)).mono fun _ h => Iff.of_eq h
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ:=volume))]
  filter_upwards [ae_restrict_mem measurableSet_Ico,ae_restrict_of_ae he] with x hx hh
  unfold intervalWave
  rw [Int.fract_eq_self.mpr hx]
  exact sum_congr rfl fun i hi => by simp only [Set.indicator,hh i hi]

theorem intervalWave_mean (hab : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1) :
    (∫ x in (0:ℝ)..1, intervalWave S a b c x) = ∑ i ∈ S, (b i - a i) • c i := by
  rw [intervalIntegral.integral_of_le zero_le_one,integral_congr_ae (intervalWave_eq S a b c)]
  rw [integral_finsetSum S]
  · apply sum_congr rfl
    intro i hi
    obtain ⟨ha,he,hb⟩ := hab i hi
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset
      (Set.Ioc_subset_Ioc ha hb),setIntegral_const,Real.volume_real_Ioc_of_le he]
  intro i _
  exact (integrable_const (c i)).indicator measurableSet_Ioc

def channelCenter (W : ι → ℝ) (r : ℝ) (i : ι) := ((W i / r - 1 : ℝ) : ℂ)

theorem centered_mean (hab : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 1)
    (hlen : ∑ i ∈ S, (b i-a i) = 1)
    (W : ι → ℝ) {r : ℝ} (hr : 0 < r) (havg : ∑ i ∈ S, (b i-a i)*W i = r) :
    (∫ x in (0:ℝ)..1, intervalWave S a b (channelCenter W r) x) = 0 := by
  rw [intervalWave_mean S a b _ hab]
  have h : ∑ i ∈ S, (b i-a i)*(W i/r-1) = 0 := by
    simp only [mul_sub,mul_one,← mul_div_assoc,sum_sub_distrib,← sum_div,havg,hlen,
      div_self hr.ne',sub_self]
  have h' := congrArg Complex.ofReal h
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_zero] at h'
  simpa only [channelCenter,Complex.real_smul] using h'

end Irregular
