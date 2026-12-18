import WaveResponse

open MeasureTheory Real Finset Filter
open scoped Topology
noncomputable section
namespace Irregular

abbrev unitCoeff (h : ℝ → ℂ) := fourierCoeffOn (show (0:ℝ) < 1 by norm_num) h

theorem unit_phase (i : ℤ) (x : ℝ) :
    phase i x = fourier i (x : AddCircle (1:ℝ)) := by
  rw [fourier_coe_apply]
  simp [phase]

theorem unit_phase_coeff (i j : ℤ) :
    unitCoeff (phase i) j = if j = i then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T:=(1:ℝ)) i) j
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  rw [unitCoeff,fourierCoeffOn_eq_integral,sub_zero,show phase (i:ℝ) =
    (fun x : ℝ => fourier i (x : AddCircle (1:ℝ))) from funext (unit_phase i)]
  simpa [Pi.single_apply] using h

theorem unit_formula (f : ℝ → ℂ) (i : ℤ) :
    unitCoeff f i = ∫ x in (0:ℝ)..1, phase (-i:ℤ) x * f x := by
  rw [unitCoeff,fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [unit_phase,smul_eq_mul]

theorem wave_cont (S : Finset ℤ) (d : ℤ → ℂ) : Continuous (wave S d) := by
  unfold wave phase
  fun_prop

theorem wave_periodic (S : Finset ℤ) (d : ℤ → ℂ) : Function.Periodic (wave S d) 1 := by
  intro x
  unfold wave
  refine sum_congr rfl fun i _ => ?_
  rw [unit_phase,unit_phase]
  simp

theorem wave_L2 (S : Finset ℤ) (d : ℤ → ℂ) :
    MemLp (wave S d) 2 (volume.restrict (Set.Ioc 0 1)) := by
  refine (memLp_two_iff_integrable_sq_norm (wave_cont S d).aestronglyMeasurable).mpr ?_
  exact ((wave_cont S d).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

theorem wave_coeff (S : Finset ℤ) (d : ℤ → ℂ) (i : ℤ) :
    unitCoeff (wave S d) i = if i ∈ S then d i else 0 := by
  rw [unit_formula]
  simp only [wave,Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · have he (j : ℤ) : (∫ x in (0:ℝ)..1, phase (-i:ℤ) x * (d j * phase j x)) =
        d j * (if i = j then 1 else 0) := by
      rw [← unit_phase_coeff,unit_formula,← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => mul_left_comm _ _ _
    simp only [he]
    simp [mul_ite]
  intro j _
  exact Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _

theorem residual_coeff (S : Finset ℤ) {h : ℝ → ℂ}
    (hf : MemLp h 2 (volume.restrict (Set.Ioc 0 1))) (i : ℤ) :
    unitCoeff (fun x => wave S (unitCoeff h) x - h x) i =
      if i ∈ S then 0 else -unitCoeff h i := by
  have hg (f : ℝ → ℂ) (h₂ : MemLp f 2 (volume.restrict (Set.Ioc 0 1))) :
      IntervalIntegrable (fun x => phase (-i:ℤ) x * f x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (modulated_L2 h₂ ((-i:ℤ):ℝ)).integrable one_le_two
  rw [unit_formula]
  simp only [mul_sub]
  rw [intervalIntegral.integral_sub (hg _ (wave_L2 _ _)) (hg h hf),← unit_formula,← unit_formula,
    wave_coeff]
  split <;> simp

end Irregular
