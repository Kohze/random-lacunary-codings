import OnlinePath
open MeasureTheory Real Finset
noncomputable section
namespace Irregular
namespace ClassPath

variable {A : Type*} [MeasurableSpace A] {s n : ℕ} {hsn : s ≤ n} {r : ℤ}
    (p : ClassPath A hsn r) {D : ℝ}

theorem start_majorant (hd : p.D ≤ D) :
    p.start ^ 2 ≤ D^2 * spread p.K p.f p.z ^ 2 := by
  have h := fun u y => p.hn u s (mem_Icc.mpr ⟨le_rfl,hsn⟩) y
  rw [← mul_pow]
  apply pow_le_pow_left₀ (integral_nonneg fun u => mul_nonneg (p.hk _) (p.online_pos hsn u))
  unfold spread
  rw [← integral_const_mul]
  refine integral_mono (p.online_int (j:=s) (mem_Icc.mpr ⟨le_rfl,hsn⟩))
    ((spread_int p.z p.hkm p.hk₂ p.hfm p.hf₂).const_mul D) ?_
  intro u
  have h₁ : p.online s u ≤ D * p.f u := cut_first s _ p.hf (L:=p.L)
    (fun v y => (h v y).1) (fun v y => (h v y).2.trans hd) (u,p.x)
  exact (mul_le_mul_of_nonneg_left h₁ (p.hk _)).trans_eq (mul_left_comm _ _ _)

theorem delta_majorant (hd : p.D ≤ D) {j : ℕ} (hj : j ∈ Ico s n) :
    p.delta j ^ 2 ≤ ((D^(Icc s j).card * (D+1))^2) * spread p.K p.f p.z ^ 2 := by
  obtain ⟨hsj,hjn⟩ := mem_Ico.mp hj
  have hD : 0 ≤ D := ((p.hn 0 s (mem_Icc.mpr ⟨le_rfl,hsn⟩) (p.x s)).1.trans
    (p.hn 0 s (mem_Icc.mpr ⟨le_rfl,hsn⟩) (p.x s)).2).trans hd
  let R := fun u => p.L u (j+1) (p.x (j+1))
  let T := D^(Icc s j).card
  have ht : 0 ≤ T := pow_nonneg hD _
  have hc (u : ℝ) : p.online j u ≤ T * p.f u := by
    unfold online cutDensity
    by_cases h : (u,p.x) ∈ survived p.L s j (prefixCap p.V p.G p.B r)
    · rw [Set.indicator_of_mem h,mul_comm T]
      apply mul_le_mul_of_nonneg_left _ (p.hf u)
      unfold T through testLikelihood
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun i hi =>
        (p.hn u i (Icc_subset_Icc le_rfl hjn.le hi) (p.x i)).1)
        fun i hi => (p.hn u i (Icc_subset_Icc le_rfl hjn.le hi) (p.x i)).2.trans hd
    rw [Set.indicator_of_notMem h]
    exact mul_nonneg ht (p.hf u)
  have hr (u : ℝ) : 0 ≤ R u ∧ R u ≤ D := by
    have h := p.hn u (j+1) (mem_Icc.mpr ⟨by omega,hjn⟩) (p.x (j+1))
    exact ⟨h.1,h.2.trans hd⟩
  have hz := spread_change_int (L:=R) (p.online_int (j:=j) (mem_Icc.mpr ⟨hsj,hjn.le⟩))
    ((p.hl _).comp measurable_prodMk_right) hr
  rw [← mul_pow,← sq_abs,← Real.norm_eq_abs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  unfold spread
  rw [← integral_const_mul]
  refine integral_mono hz.norm ((spread_int p.z p.hkm p.hk₂ p.hfm p.hf₂).const_mul _) ?_
  intro u
  change ‖(p.K (p.z-u) * p.online j u) * (R u - 1)‖ ≤ T * (D+1) * (p.K (p.z-u) * p.f u)
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (p.hk _) (p.online_pos hjn.le _))]
  have hh : ‖R u - 1‖ ≤ D+1 := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(hr u).1,(hr u).2]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hc u) (p.hk _)) hh
    (norm_nonneg _) (mul_nonneg (p.hk _) (mul_nonneg ht (p.hf u)))).trans_eq
  ring

end ClassPath
end Irregular
