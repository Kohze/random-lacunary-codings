import CopyTransfer

open MeasureTheory ProbabilityTheory Filter Finset Real
open scoped Topology
noncomputable section
namespace Irregular

theorem masked_letter_upper {Ω : Type*} (Y : ℕ → Ω → ℝ) (O : Set ℕ) (ω : Ω) {M : ℝ}
    (h : ∀ j : ℕ, 1 ≤ j → j ∈ O → Y j ω ≤ M) :
    ∀ i t : ℕ, i ≤ t → maskedSum Y O ω t-maskedSum Y O ω i ≤
      M*((observationCount O t:ℝ)-observationCount O i) := by
  classical
  intro i t hit
  have hu : (∑ j ∈ (Ioc i t).filter (fun j => j ∈ O), (Y j ω - M)) ≤ 0 := by
    apply sum_nonpos
    intro j hj
    obtain ⟨hjt,ho⟩ := mem_filter.mp hj
    exact sub_nonpos.mpr (h j ((Nat.zero_le i).trans_lt (mem_Ioc.mp hjt).1) ho)
  rw [← masked_increment Y O ω M hit] at hu
  linarith

private theorem scale_sublinear {S V R : ℕ → ℝ} {χ : ℝ}
    (hs : Tendsto (fun t : ℕ => S t/(t:ℝ)) atTop (𝓝 χ))
    (hr : Tendsto (fun t : ℕ => R t/(t:ℝ)) atTop (𝓝 0))
    (hv : ∀ t, |V t-S t| ≤ R t) :
    Tendsto (fun t : ℕ => V t/(t:ℝ)) atTop (𝓝 χ) := by
  have hd : Tendsto (fun t : ℕ => (V t-S t)/(t:ℝ)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun t => ?_) hr
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t)]
    exact div_le_div_of_nonneg_right (hv t) (by positivity)
  have h := hd.add hs
  simp only [zero_add, ← add_div, sub_add_cancel] at h
  exact h

theorem visible_scale {S V : ℕ → ℝ} {χ D : ℝ}
    (hs : Tendsto (fun t : ℕ => S t/(t:ℝ)) atTop (𝓝 χ))
    (hD : 0 ≤ D) (hV : ∀ t, |V t-S t| ≤ D*log (2+(t:ℝ))) :
    Tendsto (fun t : ℕ => V t/(t:ℝ)) atTop (𝓝 χ) := by
  have ht : Tendsto (fun t : ℕ => 2+(t:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun t : ℕ => D*log (2+(t:ℝ))/(t:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp ht).const_mul |D|
    simpa only [Function.comp_def,pow_one,one_mul,mul_zero,abs_of_nonneg hD,
      show ∀ x : ℝ, 2+x+ -2 = x from fun x => by ring, ← mul_div_assoc] using h
  exact scale_sublinear (R := fun t => D*log (2+(t:ℝ))) hs hr hV

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {χ τ : ℝ}

private theorem scale_deviation {Y : ℕ → Ω → ℝ} (hg : EndpointCoupling μ X Y Set.univ 1 χ τ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ t : ℕ in atTop, |maskedSum Y Set.univ ω t - χ*t| ≤ ε*t := by
  obtain ⟨D,hD,h⟩ := bounded_absolute_tail hg.width hg.indep hg.meas hg.bounded hg.mean
  have hr : exp (-(ε^2)/D) < 1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith) hD)
  have hu : Summable fun t : ℕ =>
      μ.real {ω | ε*t < |maskedSum Y Set.univ ω t - χ*t|} := by
    apply ((summable_geometric_of_lt_one (exp_pos _).le hr).mul_left 2).of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hp : 0 < (t:ℝ) := by positivity
    have hb := h (Icc 1 t) t hp (by simp [Nat.card_Icc]; linarith) _ (mul_pos he hp)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hb
    rw [Real.norm_of_nonneg measureReal_nonneg, ← exp_nat_mul]
    simp only [maskedSum_univ,mul_comm χ (t:ℝ)]
    refine hb.trans_eq ?_
    rw [show -((ε*(t:ℝ))^2)/(D*t) = t * (-(ε^2)/D) by field_simp]
  have hs := hu.tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hs
  filter_upwards [ae_eventually_notMem hs] with ω hω
  exact hω.mono fun _ ht => le_of_not_gt ht

/-- The copied scale has bounded independent increments with common mean.
    Concentration gives its limiting slope. The summable copy errors leave
    that limit unchanged, without a separate law for the original path. -/
theorem visible_copy_scale (A A' : ℕ → Ω → ℝ) (E : ℕ → Set Ω)
    (hs : Summable fun j => μ.real (E j))
    (hA : ∀ j : ℕ, 1 ≤ j → ∀ ω ∉ E j, |A j ω - A' j ω| ≤ 1/(j:ℝ)^2)
    (hg : EndpointCoupling μ X A' Set.univ 1 χ τ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => maskedSum A Set.univ ω t/(t:ℝ)) atTop (𝓝 χ) := by
  have hu (n : ℕ) := scale_deviation hg (show 0 < 1/((n:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr hu,copy_error μ E A A A A' hs (fun _ _ _ _ => rfl) hA]
    with ω hω hc
  obtain ⟨C,_,hC⟩ := hc
  have hr : Tendsto (fun t : ℕ => C/(t:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine scale_sublinear (S := maskedSum A' Set.univ ω) (R := fun _ => C) ?_ hr ?_
  · rw [Metric.tendsto_nhds]
    intro ε he
    obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
    have hn' : 1/((n:ℝ)+1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [(div_lt_iff₀ he).mp hn,he]
    filter_upwards [hω n, eventually_gt_atTop 0] with t ht ht'
    have hp : 0 < (t:ℝ) := by positivity
    rw [Real.dist_eq, div_sub' hp.ne',mul_comm (t:ℝ) χ,abs_div,abs_of_pos hp]
    exact ((div_le_iff₀ hp).mpr ht).trans_lt hn'
  · intro t
    simpa only [maskedSum_univ] using (hC Set.univ t).2

end Irregular
