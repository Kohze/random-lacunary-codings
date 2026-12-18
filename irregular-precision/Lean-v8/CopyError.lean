import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.PSeries

open MeasureTheory Filter Real Finset
open scoped Classical
noncomputable section
namespace Irregular

private theorem summable_tail_majorant {f g : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (hg : Summable g) (he : ∀ᶠ j in atTop, f j ≤ g j) : Summable f := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  rw [← summable_nat_add_iff n]
  exact Summable.of_nonneg_of_le (fun j => hf _) (fun j => hn _ (by omega))
    ((summable_nat_add_iff n).mpr hg)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E : ℕ → Set Ω)

theorem copy_error_summable {C c : ℝ} (hc : 0 < c)
    (he : ∀ᶠ j : ℕ in atTop, μ.real (E j) ≤ C * ((j:ℝ)+1) * exp (-c * j)) :
    Summable fun j => μ.real (E j) := by
  refine summable_tail_majorant (fun _ => measureReal_nonneg) ?_ he
  have hr : exp (-c) < 1 := exp_lt_one_iff.mpr (by linarith)
  have h := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖exp (-c)‖ < 1 by rwa [Real.norm_eq_abs, abs_of_pos (exp_pos _)])
  simp only [pow_one] at h
  refine ((h.add (summable_geometric_of_lt_one (exp_pos _).le hr)).mul_left C).congr ?_
  intro j
  rw [mul_comm (-c),exp_nat_mul]
  ring

private theorem sum_error_le_tsum (f g : ℕ → ℝ)
    (h : Summable fun j => |f j - g j|) (S : Finset ℕ) :
    |(∑ j ∈ S, f j) - ∑ j ∈ S, g j| ≤ ∑' j, |f j - g j| := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (h.sum_le_tsum _ (fun _ _ => abs_nonneg _))

/-- The random bound holds for all finite sets at once. Hence even
a path-dependent choice of the mask does not require a union bound.
No bound on the magnitudes of exceptional mismatches is needed. -/
theorem copy_error_finite [IsFiniteMeasure μ] (ℓ ℓ' A A' : ℕ → Ω → ℝ)
    (hs : Summable fun j => μ.real (E j))
    (hl : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, ℓ j ω = ℓ' j ω)
    (ha : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ S T : Finset ℕ,
      |(∑ j ∈ S, ℓ j ω) - ∑ j ∈ S, ℓ' j ω| ≤ C ∧
      |(∑ j ∈ T, A j ω) - ∑ j ∈ T, A' j ω| ≤ C := by
  have hm := hs.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hm
  filter_upwards [ae_eventually_notMem hm] with ω hω
  have h₁ : Summable fun j => |ℓ j ω - ℓ' j ω| := by
    refine summable_tail_majorant (fun j => abs_nonneg _) (summable_zero : Summable
      (fun _ : ℕ => (0:ℝ))) ?_
    filter_upwards [hω, eventually_ge_atTop 1] with j hj hj'
    rw [hl j hj' ω hj, sub_self, abs_zero]
  have h₂ : Summable fun j => |A j ω - A' j ω| := by
    refine summable_tail_majorant (fun j => abs_nonneg _)
      (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)) ?_
    filter_upwards [hω, eventually_ge_atTop 1] with j hj hj' using ha j hj' ω hj
  refine ⟨(∑' j, |ℓ j ω - ℓ' j ω|) + ∑' j, |A j ω - A' j ω|,
    add_nonneg (tsum_nonneg fun _ => abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _), ?_⟩
  intro S T
  exact ⟨(sum_error_le_tsum (fun j => ℓ j ω) (fun j => ℓ' j ω) h₁ S).trans
      (le_add_of_nonneg_right (tsum_nonneg fun _ => abs_nonneg _)),
    (sum_error_le_tsum (fun j => A j ω) (fun j => A' j ω) h₂ T).trans
      (le_add_of_nonneg_left (tsum_nonneg fun _ => abs_nonneg _))⟩

theorem copy_error [IsFiniteMeasure μ] (ℓ ℓ' A A' : ℕ → Ω → ℝ)
    (hs : Summable fun j => μ.real (E j))
    (hl : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, ℓ j ω = ℓ' j ω)
    (ha : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (O : Set ℕ) (t : ℕ),
      |(∑ j ∈ (Icc 1 t).filter (fun j => j ∈ O), ℓ j ω) -
        ∑ j ∈ (Icc 1 t).filter (fun j => j ∈ O), ℓ' j ω| ≤ C ∧
      |(∑ j ∈ Icc 1 t, A j ω) - ∑ j ∈ Icc 1 t, A' j ω| ≤ C := by
  filter_upwards [copy_error_finite μ E ℓ ℓ' A A' hs hl ha] with ω hω
  obtain ⟨C,hC,h⟩ := hω
  exact ⟨C,hC,fun O t => h ((Icc 1 t).filter (fun j => j ∈ O)) (Icc 1 t)⟩

end Irregular
