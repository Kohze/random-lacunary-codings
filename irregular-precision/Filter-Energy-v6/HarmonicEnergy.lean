import ModeEnergy
open MeasureTheory Finset Real
noncomputable section
namespace Irregular

theorem harmonic_pointwise (S : Finset ℤ) (z d : ℤ → ℂ) (w : ℤ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hd : ∀ i ∈ S, ‖d i‖^2 ≤ |(i:ℝ)| * w i ^ 2) :
    ‖∑ i ∈ S, d i * z i‖^2 ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S, |(i:ℝ)| * w i * ‖z i‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun i => d i*z i)) 2).trans
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
    (fun i hi => mul_nonneg (mul_nonneg (abs_nonneg _) (hw i hi)) (sq_nonneg _)) ?_
  intro i hi
  rw [norm_mul,mul_pow]
  exact (mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg (‖z i‖))).trans_eq (by ring)

theorem harmonic_energy {R : ℝ} (hR : 0 < R) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 R))) {a b : ℝ} (hab : a ≤ b)
    {ρ : ℝ → ℝ} {M : ℝ} (hm : 0 ≤ M) (hr : Measurable ρ)
    (hb : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ ρ x ∧ ρ x ≤ M)
    (S : Finset ℤ) (hS : ∀ i ∈ S, i ≠ 0) (d : ℤ → ℂ) (w : ℤ → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hd : ∀ i ∈ S, ‖d i‖^2 ≤ |(i:ℝ)| * w i ^ 2) (s : ℝ) :
    IntegrableOn (fun x => ρ x * ‖∑ i ∈ S, d i * bandTransform R f ((i:ℝ)*exp s*x)‖^2)
      (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b,
      ρ x * ‖∑ i ∈ S, d i * bandTransform R f ((i:ℝ)*exp s*x)‖^2) ≤
      (∑ i ∈ S, w i)^2 * (M * exp (-s)) * ∫ y in (0:ℝ)..R, ‖f y‖^2 := by
  let μ := volume.restrict (Set.Ioc a b)
  let z := fun (i : ℤ) (x : ℝ) => bandTransform R f ((i:ℝ)*exp s*x)
  let U := fun (i : ℤ) (x : ℝ) => ρ x * ‖z i x‖^2
  let W := ∑ i ∈ S, w i
  let V := fun x => W * ∑ i ∈ S, |(i:ℝ)| * w i * U i x
  have h (i : ℤ) (hi : i ∈ S) := mode_energy hR hf hab hm hr hb (hS i hi) s
  have hu (i : ℤ) (hi : i ∈ S) : Integrable (fun x => |(i:ℝ)| * w i * U i x) μ :=
    (h i hi).1.const_mul _
  have hv : Integrable V μ := (integrable_finsetSum _ hu).const_mul W
  have hd' : (fun x => ρ x * ‖∑ i ∈ S, d i * z i x‖^2) ≤ᵐ[μ] V := by
    filter_upwards [hb] with x hx
    refine (mul_le_mul_of_nonneg_left (harmonic_pointwise S (fun i => z i x) d w hw hd) hx.1).trans_eq ?_
    unfold V W U
    rw [mul_left_comm,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have hc (i : ℤ) : Continuous (z i) :=
    (continuous_band hR hf).comp (continuous_const.mul continuous_id)
  have hc' : Continuous fun x => ∑ i ∈ S, d i * z i x :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (hc i)
  have hj : Integrable (fun x => ρ x * ‖∑ i ∈ S, d i * z i x‖^2) μ := by
    refine hv.mono' (hr.mul (hc'.norm.pow 2).measurable).aestronglyMeasurable ?_
    filter_upwards [hb,hd'] with x hx hxx
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 (sq_nonneg _))]
    exact hxx
  refine ⟨hj,?_⟩
  apply (integral_mono_ae hj hv hd').trans
  unfold V
  rw [integral_const_mul,integral_finsetSum S hu]
  let E := ∫ y in (0:ℝ)..R, ‖f y‖^2
  have hsum : (∑ i ∈ S, ∫ x, |(i:ℝ)| * w i * U i x ∂μ) ≤
      ∑ i ∈ S, w i * (M * exp (-s) * E) := by
    apply sum_le_sum
    intro i hi
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (h i hi).2 (mul_nonneg (abs_nonneg _) (hw i hi))).trans_eq
    change |(i:ℝ)| * w i * (M * (exp (-s) / |(i:ℝ)|) * E) = _
    have hi' : |(i:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hS i hi)
    field_simp
  rw [← sum_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (sum_nonneg hw)).trans_eq (by unfold E; ring)

end Irregular
