import KernelEnergy

open MeasureTheory Real Filter Finset
noncomputable section
namespace Irregular

theorem intervalWave_measurable {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (c : ι → ℂ) :
    Measurable (intervalWave S a b c) := by
  unfold intervalWave
  have hmono : Monotone (fun x : ℝ => (⌊x⌋:ℝ)) :=
    fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hm : Measurable (Int.fract : ℝ → ℝ) := measurable_id.sub hmono.measurable
  exact Finset.measurable_fun_sum S fun i _ =>
    (measurable_const.indicator measurableSet_Ico).comp hm

def binResponse (F : ℝ → ℂ) (g ρ : ℝ → ℝ) (h : ℝ → ℂ)
    (s a b : ℝ) (B : Set ℝ) :=
  ∫ x in Set.Ioc a b, ∫ z, squareResponse F (binDensity volume g B) ρ h s z x

/-- For a fixed incoming density the next kernel is averaged with the
    true masses of the bins. There is no lower bound on these masses. -/
theorem averaged_kernel {F : ℝ → ℂ} {g ρ : ℝ → ℝ} {h : ℝ → ℂ}
    {a b C L : ℝ} (s : ℝ)
    (hf : Measurable F) (hr : Measurable ρ) (hh : Measurable h)
    (hr₀ : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x)
    (hi : Integrable (fun u => ‖F u‖^2))
    (hs : ∀ u, u ∉ Set.Icc (-L) L → F u = 0)
    (ho : OscillationBound a b ρ h C)
    {M : ℝ} (hM : 0 ≤ M) (hg : Measurable g) (hg' : Integrable g)
    (hb : ∀ᵐ u, 0 ≤ g u ∧ g u ≤ M)
    {ι : Type*} (S : Finset ι) (B : ι → Set ℝ) (hB : ∀ i ∈ S, MeasurableSet (B i))
    {c G : ℝ} (hcard : (S.card:ℝ) ≤ c * exp G) :
    ∑ i ∈ S, (∫ u in B i, g u) * binResponse F g ρ h s a b (B i) ≤
      C * c * M * exp L * exp (G-s) * ∫ u, ‖F u‖^2 := by
  let A := C * exp L * exp (-s) * ∫ u, ‖F u‖^2
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (mul_nonneg ho.1 (exp_pos _).le) (exp_pos _).le)
    (integral_nonneg fun _ => sq_nonneg _)
  apply le_trans _ ((mul_le_mul_of_nonneg_left (total_bin_energy volume hg' hM hb S B hB hcard)
    hA).trans_eq (show A * (c*M*exp G) = _ from by unfold A; rw [sub_eq_add_neg,exp_add]; ring))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi'
  let K := binDensity volume g (B i)
  have hm : Measurable K := (hg.indicator (hB i hi')).div_const _
  have hj := (single_bin_energy volume hg' hM hb (hB i hi')).1
  have he := (kernel_energy s hf hm hr hh hr₀ hi hj hs ho).2.2
  have hmass : 0 ≤ ∫ u in B i, g u :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hb.mono fun _ h' => h'.1))
  apply (mul_le_mul_of_nonneg_left he hmass).trans_eq
  unfold A K
  ring

end Irregular
